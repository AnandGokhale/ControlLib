/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas, Anand Gokhale
-/
module

public import ControlLib.LinearSystems.LyapunovStability
public import ControlLib.LinearSystems.Stability.DefsStability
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

George Pappas's statements and proofs, copied from LinearSystems, for the results where
ControlLib's own versions (`LinearSystems/Stability/`) are weaker or missing. Stability notions are
those of chapter 9 (`LinearSystems/LyapunovStability.lean`); Hurwitz and Schur matrices are
ControlLib's `IsHurwitz` and `IsSchur`, with George's spectrum form proved as
`isHurwitz_iff_forall_mem_spectrum` and `isSchur_iff_forall_mem_spectrum`. See the book-port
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

open Matrix MeasureTheory intervalIntegral Filter Topology ProbabilityTheory
open scoped Matrix
variable {n m p : ℕ}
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

open Matrix MeasureTheory intervalIntegral Filter Topology ProbabilityTheory
open scoped Matrix
variable {n m p : ℕ}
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

/-- Helper: `f` decays exponentially on `[0, ∞)`. -/
def ExpDecay (f : ℝ → ℝ) : Prop :=
  ∃ C β : ℝ, 0 < β ∧ ∀ t, 0 ≤ t → f t ≤ C * Real.exp (-β * t)

/-- Helper. -/
lemma complexify_pow (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : complexify (A ^ k) = complexify A ^ k
    := by
  induction k with
  | zero => ext i j; simp [complexify, Matrix.one_apply]; split_ifs <;> simp
  | succ k ih => rw [pow_succ, complexify_mul, ih, pow_succ]

/-- Helper (expDecay_mono). -/
lemma expDecay_mono {f g : ℝ → ℝ} (hf : ExpDecay f) (h : ∀ t, 0 ≤ t → g t ≤ f t) :
    ExpDecay g := by
  obtain ⟨C, β, hβ, hf⟩ := hf
  exact ⟨C, β, hβ, fun t ht => (h t ht).trans (hf t ht)⟩

/-- Helper (expDecay_zero). -/
lemma expDecay_zero : ExpDecay (fun _ => 0) := ⟨0, 1, one_pos, fun t _ => by simp⟩

/-- Helper (expDecay_add). -/
lemma expDecay_add {f g : ℝ → ℝ} (hf : ExpDecay f) (hg : ExpDecay g) :
    ExpDecay (fun t => f t + g t) := by
  obtain ⟨C₁, β₁, h₁, hf⟩ := hf
  obtain ⟨C₂, β₂, h₂, hg⟩ := hg
  refine ⟨max C₁ 0 + max C₂ 0, min β₁ β₂, lt_min h₁ h₂, fun t ht => ?_⟩
  have e1 : Real.exp (-β₁ * t) ≤ Real.exp (-min β₁ β₂ * t) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_left β₁ β₂])
  have e2 : Real.exp (-β₂ * t) ≤ Real.exp (-min β₁ β₂ * t) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_right β₁ β₂])
  have p1 : C₁ * Real.exp (-β₁ * t) ≤ max C₁ 0 * Real.exp (-min β₁ β₂ * t) :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left e1 (le_max_right _ _))
  have p2 : C₂ * Real.exp (-β₂ * t) ≤ max C₂ 0 * Real.exp (-min β₁ β₂ * t) :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left e2 (le_max_right _ _))
  linarith [hf t ht, hg t ht]

/-- Helper (expDecay_sum). -/
lemma expDecay_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} (h : ∀ i ∈ s, ExpDecay (f i)) :
    ExpDecay (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using expDecay_zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact expDecay_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Helper: Decay along a generalized eigenvector with eigenvalue in the open left half plane. -/
lemma expDecay_genEigen (M : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) (hμ : μ.re < 0) (k : ℕ)
    (v : Fin n → ℂ) (hv : (M - μ • 1) ^ k *ᵥ v = 0) :
    ExpDecay (fun t => ‖NormedSpace.exp ((t : ℂ) • M) *ᵥ v‖) := by
  set N := M - μ • (1 : Matrix (Fin n) (Fin n) ℂ) with hN
  set β := -μ.re / 2 with hβ
  have hβpos : 0 < β := by rw [hβ]; linarith
  let L : Matrix (Fin n) (Fin n) ℂ →L[ℂ] (Fin n → ℂ) := LinearMap.toContinuousLinearMap
    { toFun := fun X => X *ᵥ v
      map_add' := fun X Y => add_mulVec X Y v
      map_smul' := fun c X => smul_mulVec c X v }
  -- the exponential series of `tN` applied to `v` is a finite sum
  have hfin : ∀ t : ℝ, NormedSpace.exp ((t : ℂ) • N) *ᵥ v =
      ∑ i ∈ Finset.range k, ((i.factorial : ℂ)⁻¹ * (t : ℂ) ^ i) • (N ^ i *ᵥ v) := by
    intro t
    have hs := L.hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((t : ℂ) • N))
    have hz : ∀ i ∉ Finset.range k,
        L (((i.factorial : ℂ)⁻¹) • ((t : ℂ) • N) ^ i) = 0 := by
      intro i hi
      simp only [Finset.mem_range, not_lt] at hi
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
      change (((k + j).factorial : ℂ)⁻¹ • ((t : ℂ) • N) ^ (k + j)) *ᵥ v = 0
      rw [smul_pow, smul_smul, smul_mulVec, pow_add, add_comm k j, pow_add, ← mulVec_mulVec, hv,
        mulVec_zero, smul_zero]
    have := hs.unique (hasSum_sum_of_ne_finset_zero hz)
    change L _ = _
    erw [this]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (((i.factorial : ℂ)⁻¹) • ((t : ℂ) • N) ^ i) *ᵥ v = _
    rw [smul_pow, smul_smul, smul_mulVec]
  have hsplit : ∀ t : ℝ, NormedSpace.exp ((t : ℂ) • M) =
      Complex.exp ((t : ℂ) * μ) • NormedSpace.exp ((t : ℂ) • N) := by
    intro t
    have h1 : (t : ℂ) • M = ((t : ℂ) * μ) • (1 : Matrix (Fin n) (Fin n) ℂ) + (t : ℂ) • N := by
      rw [hN, smul_sub, mul_smul]; abel
    have hc : Commute (((t : ℂ) * μ) • (1 : Matrix (Fin n) (Fin n) ℂ)) ((t : ℂ) • N) :=
      ((Commute.one_left N).smul_left _).smul_right _
    have he : NormedSpace.exp (((t : ℂ) * μ) • (1 : Matrix (Fin n) (Fin n) ℂ)) =
        Complex.exp ((t : ℂ) * μ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      rw [← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one,
        Complex.exp_eq_exp_ℂ]
      exact (NormedSpace.algebraMap_exp_comm _).symm
    calc NormedSpace.exp ((t : ℂ) • M)
        = NormedSpace.exp (((t : ℂ) * μ) • (1 : Matrix (Fin n) (Fin n) ℂ) + (t : ℂ) • N) := by
          rw [h1]
      _ = NormedSpace.exp (((t : ℂ) * μ) • (1 : Matrix (Fin n) (Fin n) ℂ)) *
            NormedSpace.exp ((t : ℂ) • N) := NormedSpace.exp_add_of_commute hc
      _ = _ := by erw [he]; rw [smul_mul_assoc, one_mul]
  refine ⟨∑ i ∈ Finset.range k, ‖N ^ i *ᵥ v‖ / β ^ i, β, hβpos, fun t ht => ?_⟩
  dsimp only
  rw [hsplit, smul_mulVec, hfin, norm_smul, Complex.norm_exp]
  have hre : ((t : ℂ) * μ).re = t * μ.re := by simp
  rw [hre]
  have hterm : ∀ i ∈ Finset.range k,
      ‖((i.factorial : ℂ)⁻¹ * (t : ℂ) ^ i) • (N ^ i *ᵥ v)‖ ≤
        Real.exp (β * t) * (‖N ^ i *ᵥ v‖ / β ^ i) := by
    intro i _
    rw [norm_smul, norm_mul, norm_inv, norm_pow, Complex.norm_real, Complex.norm_natCast,
      Real.norm_of_nonneg ht]
    have hfac := Real.pow_div_factorial_le_exp _ (mul_nonneg hβpos.le ht) i
    have hpos : 0 < β ^ i := pow_pos hβpos i
    have : (i.factorial : ℝ)⁻¹ * t ^ i = (β * t) ^ i / i.factorial / β ^ i := by
      rw [mul_pow]; field_simp
    rw [this]
    calc (β * t) ^ i / i.factorial / β ^ i * ‖N ^ i *ᵥ v‖
        ≤ Real.exp (β * t) / β ^ i * ‖N ^ i *ᵥ v‖ :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hfac hpos.le) (norm_nonneg _)
      _ = _ := by ring
  calc Real.exp (t * μ.re) * ‖∑ i ∈ Finset.range k,
        ((i.factorial : ℂ)⁻¹ * (t : ℂ) ^ i) • (N ^ i *ᵥ v)‖
      ≤ Real.exp (t * μ.re) * ∑ i ∈ Finset.range k, Real.exp (β * t) * (‖N ^ i *ᵥ v‖ / β ^ i) :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm))
          (Real.exp_pos _).le
    _ = (∑ i ∈ Finset.range k, ‖N ^ i *ᵥ v‖ / β ^ i) * Real.exp (-β * t) := by
        rw [← Finset.mul_sum, ← mul_assoc, ← Real.exp_add, mul_comm]
        congr 2
        rw [hβ]; ring

/-- Helper (pow_sub_smul_apply). -/
lemma pow_sub_smul_apply (M : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) (k : ℕ) (w : Fin n → ℂ) :
    ((M.mulVecLin - μ • (1 : Module.End ℂ (Fin n → ℂ))) ^ k) w = (M - μ • 1) ^ k *ᵥ w := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp, ih, pow_succ, ← mulVec_mulVec]
    simp [sub_mulVec, smul_mulVec]

/-- Helper (no book label, l10:lem:growth): along a generalized eigenvector,
`(M - μI)^k v = 0`, the exponential is a finite sum,
`e^{tM}v = e^{tμ} ∑_{i<k} tⁱ/i! (M - μI)ⁱ v`. -/
lemma exp_smul_mulVec_of_pow_mulVec_eq_zero (M : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) (k : ℕ)
    (v : Fin n → ℂ) (hv : (M - μ • 1) ^ k *ᵥ v = 0) (t : ℝ) :
    NormedSpace.exp ((t : ℂ) • M) *ᵥ v = Complex.exp ((t : ℂ) * μ) •
      ∑ i ∈ Finset.range k, ((i.factorial : ℂ)⁻¹ * (t : ℂ) ^ i) • ((M - μ • 1) ^ i *ᵥ v) := by
  set N := M - μ • (1 : Matrix (Fin n) (Fin n) ℂ) with hN
  let L : Matrix (Fin n) (Fin n) ℂ →L[ℂ] (Fin n → ℂ) := LinearMap.toContinuousLinearMap
    { toFun := fun X => X *ᵥ v
      map_add' := fun X Y => add_mulVec X Y v
      map_smul' := fun c X => smul_mulVec c X v }
  have hfin : NormedSpace.exp ((t : ℂ) • N) *ᵥ v =
      ∑ i ∈ Finset.range k, ((i.factorial : ℂ)⁻¹ * (t : ℂ) ^ i) • (N ^ i *ᵥ v) := by
    have hs := L.hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((t : ℂ) • N))
    have hz : ∀ i ∉ Finset.range k,
        L (((i.factorial : ℂ)⁻¹) • ((t : ℂ) • N) ^ i) = 0 := by
      intro i hi
      simp only [Finset.mem_range, not_lt] at hi
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
      change (((k + j).factorial : ℂ)⁻¹ • ((t : ℂ) • N) ^ (k + j)) *ᵥ v = 0
      rw [smul_pow, smul_smul, smul_mulVec, pow_add, add_comm k j, pow_add, ← mulVec_mulVec, hv,
        mulVec_zero, smul_zero]
    have := hs.unique (hasSum_sum_of_ne_finset_zero hz)
    change L _ = _
    erw [this]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (((i.factorial : ℂ)⁻¹) • ((t : ℂ) • N) ^ i) *ᵥ v = _
    rw [smul_pow, smul_smul, smul_mulVec]
  have h1 : (t : ℂ) • M = ((t : ℂ) * μ) • (1 : Matrix (Fin n) (Fin n) ℂ) + (t : ℂ) • N := by
    rw [hN, smul_sub, mul_smul]; abel
  have hc : Commute (((t : ℂ) * μ) • (1 : Matrix (Fin n) (Fin n) ℂ)) ((t : ℂ) • N) :=
    ((Commute.one_left N).smul_left _).smul_right _
  have he : NormedSpace.exp (((t : ℂ) * μ) • (1 : Matrix (Fin n) (Fin n) ℂ)) =
      Complex.exp ((t : ℂ) * μ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one,
      Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.algebraMap_exp_comm _).symm
  have hsplit : NormedSpace.exp ((t : ℂ) • M) =
      Complex.exp ((t : ℂ) * μ) • NormedSpace.exp ((t : ℂ) • N) :=
    calc NormedSpace.exp ((t : ℂ) • M)
        = NormedSpace.exp (((t : ℂ) * μ) • (1 : Matrix (Fin n) (Fin n) ℂ) + (t : ℂ) • N) := by
          rw [h1]
      _ = NormedSpace.exp (((t : ℂ) * μ) • (1 : Matrix (Fin n) (Fin n) ℂ)) *
            NormedSpace.exp ((t : ℂ) • N) := NormedSpace.exp_add_of_commute hc
      _ = _ := by erw [he]; rw [smul_mul_assoc, one_mul]
  rw [hsplit, smul_mulVec, hfin]

/-- Helper: For Hurwitz `A`, `‖e^{At} v‖` decays exponentially for every complex vector `v`. -/
lemma expDecay_complex (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsHurwitz A) (v : Fin n → ℂ) :
    ExpDecay (fun t => ‖NormedSpace.exp ((t : ℂ) • complexify A) *ᵥ v‖) := by
  rw [isHurwitz_iff_forall_mem_spectrum] at hA
  set M := complexify A
  have htop := Module.End.iSup_maxGenEigenspace_eq_top M.mulVecLin
  have hv : v ∈ ⨆ μ, Module.End.maxGenEigenspace M.mulVecLin μ := by rw [htop]; trivial
  refine Submodule.iSup_induction _
    (motive := fun v => ExpDecay (fun t => ‖NormedSpace.exp ((t : ℂ) • M) *ᵥ v‖)) hv ?_ ?_ ?_
  · intro μ w hw
    obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ μ w).mp hw
    rw [pow_sub_smul_apply] at hk
    by_cases hw0 : w = 0
    · simpa [hw0] using expDecay_zero
    have hspec : μ ∈ spectrum ℂ M := by
      by_contra hμ
      rw [spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one] at hμ
      have hu : IsUnit ((M - μ • 1) ^ k) := by
        have : M - μ • 1 = -(μ • 1 - M) := by abel
        rw [this]; exact hμ.neg.pow k
      obtain ⟨u, hu⟩ := hu
      apply hw0
      calc w = (↑u⁻¹ * ↑u : Matrix (Fin n) (Fin n) ℂ) *ᵥ w := by rw [Units.inv_mul, one_mulVec]
        _ = 0 := by rw [← mulVec_mulVec, hu, hk, mulVec_zero]
    exact expDecay_genEigen M μ (hA μ hspec) k w hk
  · simpa using expDecay_zero
  · intro x y hx hy
    refine expDecay_mono (expDecay_add hx hy) fun t _ => ?_
    rw [mulVec_add]
    exact norm_add_le _ _

/-- Helper (expm_entry_decay). -/
lemma expm_entry_decay (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsHurwitz A) (i j : Fin n) :
    ExpDecay (fun t => |NormedSpace.exp ((t : ℝ) • A) i j|) := by
  refine expDecay_mono (expDecay_complex A hA (Pi.single j 1)) fun t _ => ?_
  have : |NormedSpace.exp ((t : ℝ) • A) i j| = ‖(NormedSpace.exp ((t : ℂ) • complexify A) *ᵥ
      Pi.single j 1) i‖ := by
    rw [← complexify_expm]
    simp [complexify, mulVec, dotProduct, Pi.single_apply]
  rw [this]
  exact norm_le_pi_norm _ i

/-- Helper: For Hurwitz `A`, the entries of `e^{At}` decay exponentially, uniformly. -/
lemma expm_decay (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsHurwitz A) :
    ∃ C β : ℝ, 0 < β ∧ ∀ t, 0 ≤ t → ∀ i j, |NormedSpace.exp ((t : ℝ) • A) i j| ≤ C * Real.exp (-β *
        t) := by
  obtain ⟨C, β, hβ, h⟩ := expDecay_sum (Finset.univ ×ˢ Finset.univ)
    (f := fun p t => |NormedSpace.exp ((t : ℝ) • A) p.1 p.2|) fun p _ => expm_entry_decay A hA p.1
        p.2
  refine ⟨C, β, hβ, fun t ht i j => le_trans ?_ (h t ht)⟩
  exact Finset.single_le_sum (f := fun p : Fin n × Fin n => |NormedSpace.exp ((t : ℝ) • A) p.1 p.2|)
    (fun p _ => abs_nonneg _)
    (by simp : (i, j) ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)))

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

/-- Helper (no book label): `toℂ (Mᵀ) = (complexify M)ᵀ`. -/
lemma complexify_transpose {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℝ) : complexify Mᵀ = (complexify
    M)ᵀ := by
  ext i j
  rfl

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
The book states the bounds when `P > 0` (`Stability/Lyapunov`, `isPosDefFun_quadForm_iff`);
they hold for every symmetric `P`. -/
theorem quadForm_bounds_of_charpoly_eq_prod (P : Matrix (Fin n) (Fin n) ℝ) (hP : Pᵀ = P)
    (lam : Fin n → ℝ) (hlam : P.charpoly = ∏ i, (Polynomial.X - Polynomial.C (lam i))) :
    ∀ x : Fin n → ℝ, (⨅ i, lam i) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (P *ᵥ x) ∧
      x ⬝ᵥ (P *ᵥ x) ≤ (⨆ i, lam i) * (x ⬝ᵥ x) := by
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
  have hn : x ⬝ᵥ x = ∑ i, (q i ⬝ᵥ x) ^ 2 := by simpa using hnorm x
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

/-- Helper (no book label, l10:thm:marginal): a defective eigenvalue `μ` has a vector `w` with
`(M - μI)²w = 0` and `(M - μI)w ≠ 0`. -/
lemma exists_defective_vec (M : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ)
    (h : ¬ IsSemisimpleEigenvalue M μ) :
    ∃ w : Fin n → ℂ, (M - μ • 1) ^ 2 *ᵥ w = 0 ∧ (M - μ • 1) *ᵥ w ≠ 0 := by
  classical
  rw [isSemisimpleEigenvalue_iff_maxGenEigenspace] at h
  have hlt : Module.End.eigenspace M.mulVecLin μ < Module.End.maxGenEigenspace M.mulVecLin μ :=
    lt_of_le_of_ne Module.End.eigenspace_le_maxGenEigenspace (Ne.symm h)
  obtain ⟨v, hv, hve⟩ := IsConcreteLE.exists_of_lt hlt
  rw [Module.End.mem_maxGenEigenspace] at hv
  have hex : ∃ k, (M - μ • 1) ^ k *ᵥ v = 0 := by
    obtain ⟨k, hk⟩ := hv; exact ⟨k, by rwa [pow_sub_smul_apply] at hk⟩
  set m := Nat.find hex
  have hm : (M - μ • 1) ^ m *ᵥ v = 0 := Nat.find_spec hex
  have hmin : ∀ j < m, (M - μ • 1) ^ j *ᵥ v ≠ 0 := fun j hj => Nat.find_min hex hj
  have hv1 : (M - μ • 1) ^ 1 *ᵥ v ≠ 0 := by
    rw [pow_one]; intro h0; apply hve
    rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]
    rwa [sub_mulVec, sub_eq_zero, smul_mulVec, one_mulVec] at h0
  have hm2 : 2 ≤ m := by
    by_contra hlt2
    apply hv1
    rw [show 1 = (1 - m) + m by omega, pow_add, ← mulVec_mulVec, hm, mulVec_zero]
  refine ⟨(M - μ • 1) ^ (m - 2) *ᵥ v, ?_, ?_⟩
  · rw [mulVec_mulVec, ← pow_add, show 2 + (m - 2) = m by omega, hm]
  · rw [mulVec_mulVec, ← pow_succ', show m - 2 + 1 = m - 1 by omega]
    exact hmin _ (by omega)

/-- Helper (no book label, l10:thm:marginal): along an eigenvector, `e^{tM}w = e^{tμ}w`. -/
lemma exp_smul_mulVec_of_eigen (M : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) (w : Fin n → ℂ)
    (hw : M *ᵥ w = μ • w) (t : ℝ) :
    NormedSpace.exp ((t : ℂ) • M) *ᵥ w = Complex.exp (t * μ) • w := by
  rw [exp_smul_mulVec_of_pow_mulVec_eq_zero M μ 1 w
    (by rw [pow_one, sub_mulVec, hw, smul_mulVec, one_mulVec, sub_self]) t]
  simp

end S2

/-! ## From `Foundations/SVD.lean` -/

section S3

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix
variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Helper (no book label, l10:lem:growth): `e^{tM}v` grows at most like `p(t)e^{αt}`, `p` a
polynomial with nonnegative coefficients and degree `< n`, when every eigenvalue of `M` has
real part `≤ α`. -/
lemma norm_exp_smul_mulVec_le_poly (M : Matrix (Fin n) (Fin n) ℂ) (α : ℝ)
    (hα : ∀ μ ∈ spectrum ℂ M, μ.re ≤ α) (v : Fin n → ℂ) :
    ∃ p : Polynomial ℝ, (∀ k, 0 ≤ p.coeff k) ∧ p.degree < n ∧
      ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp ((t : ℂ) • M) *ᵥ v‖ ≤ p.eval t * Real.exp (α * t) := by
  have htop := Module.End.iSup_maxGenEigenspace_eq_top M.mulVecLin
  have hv : v ∈ ⨆ μ, Module.End.maxGenEigenspace M.mulVecLin μ := by rw [htop]; trivial
  refine Submodule.iSup_induction _ (motive := fun v => ∃ p : Polynomial ℝ,
    (∀ k, 0 ≤ p.coeff k) ∧ p.degree < n ∧
      ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp ((t : ℂ) • M) *ᵥ v‖ ≤ p.eval t * Real.exp (α * t))
    hv ?_ ?_ ?_
  · intro μ w hw
    rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank, Module.finrank_fin_fun,
      Module.End.mem_genEigenspace_nat, LinearMap.mem_ker, pow_sub_smul_apply] at hw
    by_cases hw0 : w = 0
    · exact ⟨0, fun k => by simp, by simp, fun t _ => by simp [hw0]⟩
    have hspec : μ ∈ spectrum ℂ M := by
      by_contra hμ
      rw [spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one] at hμ
      have hu : IsUnit ((M - μ • 1) ^ n) := by
        have : M - μ • 1 = -(μ • 1 - M) := by abel
        rw [this]; exact hμ.neg.pow n
      obtain ⟨u, hu⟩ := hu
      apply hw0
      calc w = (↑u⁻¹ * ↑u : Matrix (Fin n) (Fin n) ℂ) *ᵥ w := by rw [Units.inv_mul, one_mulVec]
        _ = 0 := by rw [← mulVec_mulVec, hu, hw, mulVec_zero]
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
    · rw [exp_smul_mulVec_of_pow_mulVec_eq_zero M μ n w hw, norm_smul, Complex.norm_exp]
      have hre : ((t : ℂ) * μ).re = t * μ.re := by simp
      rw [hre, Polynomial.eval_finsetSum, mul_comm _ (Real.exp (α * t))]
      refine mul_le_mul (Real.exp_le_exp.2 (by nlinarith [hα μ hspec]))
        ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)) (norm_nonneg _)
        (Real.exp_pos _).le
      rw [norm_smul, norm_mul, norm_inv, norm_pow, Complex.norm_real, Complex.norm_natCast,
        Real.norm_of_nonneg ht]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      apply le_of_eq; ring
  · exact ⟨0, fun k => by simp, by simp, fun t _ => by simp⟩
  · rintro x y ⟨p, hp0, hpd, hp⟩ ⟨q, hq0, hqd, hq⟩
    refine ⟨p + q, fun k => by rw [Polynomial.coeff_add]; exact add_nonneg (hp0 k) (hq0 k),
      (Polynomial.degree_add_le _ _).trans_lt (max_lt hpd hqd), fun t ht => ?_⟩
    rw [mulVec_add, Polynomial.eval_add, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hp t ht) (hq t ht))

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

/-- Helper (no book label, l10:lem:growth): `‖M‖₂ ≤ nc` when every entry has `|mᵢⱼ| ≤ c`. -/
lemma matNorm2_le_of_abs_apply_le (M : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ i j, |M i j| ≤ c) : matNorm2 M ≤ n * c := by
  refine Real.iSup_le (fun x => ?_) (by positivity)
  have hx : 0 < x.1 ⬝ᵥ x.1 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 x.2
    exact lt_of_lt_of_le (mul_self_pos.2 hj)
      (Finset.single_le_sum (f := fun j => x.1 j * x.1 j) (fun j _ => mul_self_nonneg _)
        (Finset.mem_univ j))
  have hs : ∑ i, ∑ j, M i j ^ 2 ≤ (n * c) ^ 2 := by
    calc ∑ i, ∑ j, M i j ^ 2 ≤ ∑ _i : Fin n, ∑ _j : Fin n, c ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h i j) 2
      _ = (n * c) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hcs : (M *ᵥ x.1) ⬝ᵥ (M *ᵥ x.1) ≤ (∑ i, ∑ j, M i j ^ 2) * (x.1 ⬝ᵥ x.1) := by
    simp only [dotProduct, mulVec, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => M i j) x.1
    simpa [sq, Finset.sum_mul] using h
  rw [div_le_iff₀ (Real.sqrt_pos.2 hx)]
  calc Real.sqrt ((M *ᵥ x.1) ⬝ᵥ (M *ᵥ x.1))
      ≤ Real.sqrt ((∑ i, ∑ j, M i j ^ 2) * (x.1 ⬝ᵥ x.1)) :=
        Real.sqrt_le_sqrt hcs
    _ ≤ Real.sqrt ((n * c) ^ 2 * (x.1 ⬝ᵥ x.1)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hs hx.le)
    _ = n * c * Real.sqrt (x.1 ⬝ᵥ x.1) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- `l10:lem:growth` Let `A ∈ ℝⁿˣⁿ` and `α = maxᵢ Re λᵢ` over its distinct eigenvalues. There is a
polynomial `p` with nonnegative coefficients and degree less than `n` such that
`‖e^{At}‖₂ ≤ p(t)e^{αt}` for all `t ≥ 0`. In particular, for every `β > α` there is `M_β` with
`‖e^{At}‖₂ ≤ M_β e^{βt}` for all `t ≥ 0`.
DECISION: `α` is the greatest real part over `spectrum ℂ (complexify A)` (`IsGreatest`; the book's
`n ≥ 1`
makes it exist); "degree less than `n`" is `p.degree < n` (the zero polynomial allowed). -/
private theorem matNorm2_expm_le_poly_mul_exp (A : Matrix (Fin n) (Fin n) ℝ) (α : ℝ)
    (hα : IsGreatest ((fun lam : ℂ => lam.re) '' spectrum ℂ (complexify A)) α) :
    (∃ p : Polynomial ℝ, (∀ k, 0 ≤ p.coeff k) ∧ p.degree < n ∧
      ∀ t, 0 ≤ t → matNorm2 (NormedSpace.exp ((t : ℝ) • A)) ≤ p.eval t * Real.exp (α * t)) ∧
    ∀ β : ℝ, α < β → ∃ M : ℝ, ∀ t, 0 ≤ t → matNorm2 (NormedSpace.exp ((t : ℝ) • A)) ≤ M * Real.exp
        (β * t) := by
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
  have hbound : ∀ t, 0 ≤ t → matNorm2 (NormedSpace.exp ((t : ℝ) • A)) ≤ q.eval t * Real.exp (α * t)
      := by
    intro t ht
    have hc : 0 ≤ (∑ j, p j).eval t * Real.exp (α * t) :=
      mul_nonneg (eval_nonneg_of_coeff_nonneg _ hs0 ht) (Real.exp_pos _).le
    have hent : ∀ i j, |NormedSpace.exp ((t : ℝ) • A) i j| ≤ (∑ j, p j).eval t * Real.exp (α * t)
        := by
      intro i j
      have h1 : |NormedSpace.exp ((t : ℝ) • A) i j| = ‖(NormedSpace.exp ((t : ℂ) • complexify A) *ᵥ
          Pi.single j 1) i‖ := by
        rw [← complexify_expm]
        simp [complexify, mulVec, dotProduct, Pi.single_apply]
      rw [h1]
      refine (norm_le_pi_norm _ i).trans ((hp j t ht).trans ?_)
      rw [Polynomial.eval_finsetSum, Finset.sum_mul]
      exact Finset.single_le_sum (f := fun j => (p j).eval t * Real.exp (α * t))
        (fun k _ => mul_nonneg (eval_nonneg_of_coeff_nonneg _ (hp0 k) ht) (Real.exp_pos _).le)
        (Finset.mem_univ j)
    refine (matNorm2_le_of_abs_apply_le _ _ hc hent).trans (le_of_eq ?_)
    simp only [q, Polynomial.eval_mul, Polynomial.eval_C]
    ring
  refine ⟨⟨q, hq0, hqd, hbound⟩, fun β hβ => ?_⟩
  obtain ⟨M, hM⟩ := exists_eval_mul_exp_le q hq0 α β hβ
  exact ⟨M, fun t ht => (hbound t ht).trans (hM t ht)⟩

/-- Library lemma (bridge, l04:def:matnorm): `‖Ax‖₂² ≤ (∑ᵢⱼ aᵢⱼ²)‖x‖₂²` (Cauchy–Schwarz on each
row), so the ratios in `matNorm2` are bounded. -/
theorem mulVec_dotProduct_self_le {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) (x : Fin k → ℝ) :
    (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ (∑ i, ∑ j, A i j ^ 2) * (x ⬝ᵥ x) := by
  simp only [dotProduct, mulVec, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => A i j) x
  simpa [sq, Finset.sum_mul] using h

end S3

/-! ## From `Model/Linearization.lean` -/

section S4

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix
variable {n m p : ℕ}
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

/-- Helper (no book label, l05:thm:linearization): the sup norm is at most the Euclidean norm. -/
theorem norm_le_sqrt_dotProduct_self {k : ℕ} (v : Fin k → ℝ) : ‖v‖ ≤ Real.sqrt (v ⬝ᵥ v) := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  rw [sq]
  exact Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg (v j))
    (Finset.mem_univ i)

/-- Helper (no book label, l05:thm:linearization): the Euclidean norm is at most `√k` times the
sup norm. -/
theorem sqrt_dotProduct_self_le_sqrt_card_mul_norm {k : ℕ} (v : Fin k → ℝ) :
    Real.sqrt (v ⬝ᵥ v) ≤ Real.sqrt k * ‖v‖ := by
  rw [← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_mul (Nat.cast_nonneg k)]
  refine Real.sqrt_le_sqrt ?_
  calc v ⬝ᵥ v = ∑ i, v i * v i := rfl
    _ ≤ ∑ _i : Fin k, ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ => by
        rw [← sq, ← sq_abs, ← Real.norm_eq_abs]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) 2
    _ = k * ‖v‖ ^ 2 := by simp

end S4

/-! ## From `Stability/LyapunovSolutions.lean` -/

section S5

open Set Metric Filter Topology Matrix
variable {n : ℕ}

/-- Helper (no book label, l09:thm:dt): every neighborhood of the origin contains a Euclidean
ball. -/
lemma exists_sqrt_dotProduct_lt_subset {U : Set (Fin n → ℝ)} (hU : U ∈ 𝓝 (0 : Fin n → ℝ)) :
    ∃ ρ > 0, ∀ x : Fin n → ℝ, Real.sqrt (x ⬝ᵥ x) < ρ → x ∈ U := by
  obtain ⟨ρ, hρ, hρU⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨ρ, hρ, fun x hx => hρU ?_⟩
  rw [Metric.mem_ball, dist_zero_right]
  exact (norm_le_sqrt_dotProduct x).trans_lt hx

end S5

/-! ## From `Stability/Lyapunov.lean` -/

section S6

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix
variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The origin of the discrete-time system `x(t+1) = f(x(t))` on `D` is stable (in the sense of
Lyapunov): for every `ε > 0` there is `δ > 0` such that, whenever `‖x₀‖₂ < δ`, the solution
`x(t) = fᵗ(x₀)` (the `t`-fold composition) stays in `D` and has `‖x(t)‖₂ < ε` for every
`t ∈ {0, 1, 2, …}`. The solution exists only as long as it stays in `D`, hence the condition
`fᵗ(x₀) ∈ D`. ControlLib's analogue is `DiscreteSystem.Stable`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Section 9.7 (Definition 9.2 with `t ∈ {0, 1, 2, …}`). -/
@[blueprint "def:isLyapunovStableDT"
  (title := "Stability in discrete time")
  (statement := /-- Let $f : \mathbb{R}^n \to \mathbb{R}^n$ and $D \subseteq \mathbb{R}^n$, and
    write $f^t$ for the $t$-fold composition of $f$, so that the solution of $x(t+1) = f(x(t))$
    is $x(t) = f^t(x(0))$. The origin of $x(t+1) = f(x(t))$ on $D$ is \emph{stable} (in the sense
    of Lyapunov) if for every $\varepsilon > 0$ there is $\delta > 0$ such that for every $x_0$
    with $\lVert x_0\rVert_2 < \delta$ and every $t \in \{0, 1, 2, \dots\}$,
    \[
    f^t(x_0) \in D \qquad\text{and}\qquad \lVert f^t(x_0)\rVert_2 < \varepsilon .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Section~9.7 (Definition~9.2 with $t \in \{0, 1, 2, \dots\}$).
  -/)]
def IsLyapunovStableDT (f : (Fin n → ℝ) → Fin n → ℝ) (D : Set (Fin n → ℝ)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x₀ : Fin n → ℝ, Real.sqrt (x₀ ⬝ᵥ x₀) < δ →
    ∀ t : ℕ, f^[t] x₀ ∈ D ∧ Real.sqrt (f^[t] x₀ ⬝ᵥ f^[t] x₀) < ε

/-- The origin of the discrete-time system `x(t+1) = f(x(t))` on `D` is asymptotically stable: it
is stable (`IsLyapunovStableDT`) and there is `δ₀ > 0` such that, whenever `‖x₀‖₂ < δ₀`, every
iterate `fᵗ(x₀)` lies in `D` and `‖fᵗ(x₀)‖₂ → 0` as `t → ∞`. ControlLib's analogue is
`DiscreteSystem.LocallyAsymptoticallyStable`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Section 9.7 (Definition 9.3 with `t ∈ {0, 1, 2, …}`). -/
@[blueprint "def:isAsymptoticallyStableDT"
  (title := "Asymptotic stability in discrete time")
  (statement := /-- Let $f : \mathbb{R}^n \to \mathbb{R}^n$ and $D \subseteq \mathbb{R}^n$. The
    origin of $x(t+1) = f(x(t))$ on $D$ is \emph{asymptotically stable} if it is stable
    (\cref{def:isLyapunovStableDT}) and there is $\delta_0 > 0$ such that for every $x_0$ with
    $\lVert x_0\rVert_2 < \delta_0$, $f^t(x_0) \in D$ for every $t \in \{0, 1, 2, \dots\}$ and
    \[
    \lim_{t\to\infty} \lVert f^t(x_0)\rVert_2 = 0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Section~9.7 (Definition~9.3 with $t \in \{0, 1, 2, \dots\}$).
  -/)]
def IsAsymptoticallyStableDT (f : (Fin n → ℝ) → Fin n → ℝ) (D : Set (Fin n → ℝ)) : Prop :=
  IsLyapunovStableDT f D ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ x₀ : Fin n → ℝ, Real.sqrt (x₀ ⬝ᵥ x₀) < δ₀ →
    (∀ t : ℕ, f^[t] x₀ ∈ D) ∧
      Tendsto (fun t : ℕ => Real.sqrt (f^[t] x₀ ⬝ᵥ f^[t] x₀)) atTop (𝓝 0)

/-- Helper: the quadratic form `y ↦ yᵀPy` is differentiable. -/
lemma differentiable_quadForm (P : Matrix (Fin n) (Fin n) ℝ) :
    Differentiable ℝ (fun y : Fin n → ℝ => y ⬝ᵥ (P *ᵥ y)) := by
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

/-- Helper (no book label, l10:thm:quadratic): `t ↦ e^{At}x₀` solves `ẋ = Ax` on `[0, ∞)`. -/
lemma isODESolutionOn_linear_expm (A : Matrix (Fin n) (Fin n) ℝ) (x₀ : Fin n → ℝ) :
    IsODESolutionOn (fun y => A *ᵥ y) Set.univ (Set.Ici 0) (fun t => NormedSpace.exp ((t : ℝ) • A)
        *ᵥ x₀) :=
  fun t _ => ⟨Set.mem_univ _, (((expm_deriv A).2.2.2.2 x₀).1 t).hasDerivWithinAt⟩

/-- Helper (no book label, l10:thm:quadratic): along a solution of `ẋ = Ax`,
`d/dt x(t)ᵀPx(t) = x(t)ᵀ(AᵀP + PA)x(t)` for `P = Pᵀ`. -/
lemma hasDerivWithinAt_quadForm_linear (A P : Matrix (Fin n) (Fin n) ℝ) (hP : Pᵀ = P)
    {x : ℝ → Fin n → ℝ} {I : Set ℝ} {t : ℝ} (hx : HasDerivWithinAt x (A *ᵥ x t) I t) :
    HasDerivWithinAt (fun s => x s ⬝ᵥ (P *ᵥ x s)) (x t ⬝ᵥ ((Aᵀ * P + P * A) *ᵥ x t)) I t := by
  have h := ((differentiable_quadForm P) (x t)).hasFDerivAt.comp_hasDerivWithinAt t hx
  rw [← (lieDeriv_quadForm_linear A P hP).1 (x t)]
  exact h

/-- Helper (no book label, l10:thm:quadratic): a bound `‖x(t)‖₂ ≤ K‖x(0)‖₂` on all
solutions of `ẋ = Ax` gives stability. -/
lemma isLyapunovStable_linear_of_sol_bound (A : Matrix (Fin n) (Fin n) ℝ) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ x : ℝ → Fin n → ℝ, IsODESolutionOn (fun y => A *ᵥ y) Set.univ (Set.Ici 0) x →
      ∀ t, 0 ≤ t → Real.sqrt (x t ⬝ᵥ x t) ≤ K * Real.sqrt (x 0 ⬝ᵥ x 0)) :
    IsLyapunovStable (fun y => A *ᵥ y) Set.univ := by
  intro ε hε
  have hK1 : 0 < K + 1 := by linarith
  refine ⟨ε / (K + 1), div_pos hε hK1, fun x₀ hx₀ => ⟨⟨_, isODESolutionOn_linear_expm A x₀,
    by simp⟩, fun x hx h0 t ht => ?_⟩⟩
  rw [← h0] at hx₀
  calc Real.sqrt (x t ⬝ᵥ x t) ≤ K * Real.sqrt (x 0 ⬝ᵥ x 0) := h x hx t ht
    _ ≤ K * (ε / (K + 1)) := mul_le_mul_of_nonneg_left hx₀.le hK
    _ < (K + 1) * (ε / (K + 1)) := mul_lt_mul_of_pos_right (by linarith) (div_pos hε hK1)
    _ = ε := by field_simp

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

/-- Helper (no book label, l10:thm:quadratic): every vector of `ℝ⁰` has norm `0`. -/
lemma sqrt_dotProduct_fin_zero (x : Fin 0 → ℝ) : Real.sqrt (x ⬝ᵥ x) = 0 := by
  simp [dotProduct]

open Polynomial (X C) in
/-- `l10:thm:quadratic` (part: (i)) Let `P = Pᵀ > 0` and `Q = -(AᵀP + PA)`. If `Q ≥ 0` the
origin of `ẋ = Ax` is stable, and `‖x(t)‖₂ ≤ √(λ_max(P)/λ_min(P)) ‖x₀‖₂` for all `t ≥ 0` and all
`x₀`.
DECISION: `Q` is a variable with `AᵀP + PA = -Q`; `λ_min(P)`, `λ_max(P)` through an eigenvalue list
of `P` with repetition. -/
private theorem isLyapunovStable_linear_of_lyapunov_eq (A P Q : Matrix (Fin n) (Fin n) ℝ) (hP :
    P.PosDef)
    (hPQ : Aᵀ * P + P * A = -Q) (lamP : Fin n → ℝ)
    (hlamP : P.charpoly = ∏ i, (X - C (lamP i))) (hQ : Q.PosSemidef) :
    IsLyapunovStable (fun y => A *ᵥ y) Set.univ ∧
    ∀ x : ℝ → Fin n → ℝ, IsODESolutionOn (fun y => A *ᵥ y) Set.univ (Set.Ici 0) x →
      ∀ t, 0 ≤ t → Real.sqrt (x t ⬝ᵥ x t) ≤
        Real.sqrt ((⨆ i, lamP i) / (⨅ i, lamP i)) * Real.sqrt (x 0 ⬝ᵥ x 0) := by
  have hPs : Pᵀ = P := transpose_eq_of_posSemidef hP.posSemidef
  have hb := quadForm_bounds_of_charpoly_eq_prod P hPs lamP hlamP
  have hlpos := (definite_eigenvalue_test P hPs lamP hlamP).1.1 hP
  have hQx : ∀ y : Fin n → ℝ, 0 ≤ y ⬝ᵥ (Q *ᵥ y) := fun y => by
    simpa using (posSemidef_iff_dotProduct_mulVec.1 hQ).2 y
  have hbound : ∀ x : ℝ → Fin n → ℝ, IsODESolutionOn (fun y => A *ᵥ y) Set.univ (Set.Ici 0) x →
      ∀ t, 0 ≤ t → Real.sqrt (x t ⬝ᵥ x t) ≤
        Real.sqrt ((⨆ i, lamP i) / (⨅ i, lamP i)) * Real.sqrt (x 0 ⬝ᵥ x 0) := by
    intro x hx t ht
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [sqrt_dotProduct_fin_zero, sqrt_dotProduct_fin_zero, mul_zero]
    have hmin := ciInf_pos_of_forall_pos hn lamP hlpos
    have hmax : 0 < ⨆ i, lamP i := hmin.trans_le (ciInf_le_ciSup_fin hn lamP)
    have hV : x t ⬝ᵥ (P *ᵥ x t) ≤ x 0 ⬝ᵥ (P *ᵥ x 0) := by
      have := le_exp_mul_of_deriv_le_neg_mul (fun s => x s ⬝ᵥ (P *ᵥ x s))
        (fun s => x s ⬝ᵥ ((Aᵀ * P + P * A) *ᵥ x s)) 0
        (fun s hs => hasDerivWithinAt_quadForm_linear A P hPs (hx s hs).2)
        (fun s _ => by
          simp only [hPQ, neg_mulVec, dotProduct_neg, neg_zero, zero_mul, neg_nonpos]
          exact hQx _) t ht
      simpa using this
    have h1 := (hb (x t)).1
    have h2 := (hb (x 0)).2
    have key : x t ⬝ᵥ x t ≤ (⨆ i, lamP i) / (⨅ i, lamP i) * (x 0 ⬝ᵥ x 0) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hmin]; nlinarith
    rw [← Real.sqrt_mul (div_pos hmax hmin).le]
    exact Real.sqrt_le_sqrt key
  refine ⟨isLyapunovStable_linear_of_sol_bound A _ (Real.sqrt_nonneg _) hbound, hbound⟩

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

/-- Helper (no book label, l10:thm:lyapunov): for an asymptotically stable `ẋ = Ax`, every entry
of `e^{At}` tends to `0`. -/
lemma tendsto_expm_apply_of_isAsymptoticallyStable (A : Matrix (Fin n) (Fin n) ℝ)
    (h : IsAsymptoticallyStable (fun y => A *ᵥ y) Set.univ) (i j : Fin n) :
    Tendsto (fun t => NormedSpace.exp ((t : ℝ) • A) i j) atTop (𝓝 0) := by
  obtain ⟨_, δ, hδ, h⟩ := h
  set c := δ / 2
  have hc : 0 < c := by positivity
  set x₀ : Fin n → ℝ := c • Pi.single j 1
  have hx₀ : Real.sqrt (x₀ ⬝ᵥ x₀) < δ := by
    have : x₀ ⬝ᵥ x₀ = c * c := by simp [x₀]
    rw [this, Real.sqrt_mul_self hc.le]; simp only [c]; linarith
  have hb := (h x₀ hx₀).2 _ (isODESolutionOn_linear_expm A x₀) (by simp)
  refine squeeze_zero_norm' ?_ (by simpa using hb.div_const c)
  refine Eventually.of_forall fun t => ?_
  have he : (NormedSpace.exp ((t : ℝ) • A) *ᵥ x₀) i = c * NormedSpace.exp ((t : ℝ) • A) i j := by
      simp [x₀, mulVec_smul]
  rw [Real.norm_eq_abs, le_div_iff₀ hc, mul_comm, ← abs_of_pos hc, ← abs_mul, ← he,
    ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  rw [sq, dotProduct]
  exact Finset.single_le_sum (f := fun k => (NormedSpace.exp ((t : ℝ) • A) *ᵥ x₀) k *
      (NormedSpace.exp ((t : ℝ) • A) *ᵥ x₀) k)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)

/-- Helper (no book label, l10:thm:lyapunov): if the origin of `ẋ = Ax` is asymptotically stable,
`A` is Hurwitz. -/
lemma isHurwitz_of_isAsymptoticallyStable (A : Matrix (Fin n) (Fin n) ℝ)
    (h : IsAsymptoticallyStable (fun y => A *ᵥ y) Set.univ) : IsHurwitz A := by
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
  have htend : Tendsto (fun t => (complexify (NormedSpace.exp ((t : ℝ) • A)) *ᵥ w) i) atTop (𝓝 0)
      := by
    have : Tendsto (fun t => ∑ j, ((NormedSpace.exp ((t : ℝ) • A) i j : ℝ) : ℂ) * w j) atTop
        (𝓝 (∑ j : Fin n, ((0 : ℝ) : ℂ) * w j)) :=
      tendsto_finsetSum _ fun j _ => ((Complex.continuous_ofReal.tendsto 0).comp
        (tendsto_expm_apply_of_isAsymptoticallyStable A h i j)).mul_const _
    simpa [mulVec, dotProduct, complexify] using this
  have hpos : 0 < ‖w i‖ := norm_pos_iff.2 hi
  have hn : Tendsto (fun t => ‖(complexify (NormedSpace.exp ((t : ℝ) • A)) *ᵥ w) i‖) atTop (𝓝 0) :=
      by
    simpa using htend.norm
  obtain ⟨t, ht⟩ := ((hn.eventually (gt_mem_nhds hpos)).and
    (eventually_ge_atTop 0)).exists
  rw [hexp, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_exp] at ht
  have : 1 ≤ Real.exp ((t * μ).re) := Real.one_le_exp (by simp; nlinarith [ht.2])
  nlinarith [ht.1]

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

/-- Helper (no book label, l10:thm:lyapunov): two symmetric matrices with the same quadratic
form are equal. -/
lemma eq_of_quadForm_eq {P R : Matrix (Fin n) (Fin n) ℝ} (hP : Pᵀ = P) (hR : Rᵀ = R)
    (h : ∀ x, x ⬝ᵥ (P *ᵥ x) = x ⬝ᵥ (R *ᵥ x)) : P = R := by
  have hq : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n),
      (Pi.single a 1 : Fin n → ℝ) ⬝ᵥ (M *ᵥ Pi.single b 1) = M a b := fun M a b => by simp
  ext i j
  have h1 := h (Pi.single i 1 + Pi.single j 1)
  have h2 := h (Pi.single i 1)
  have h3 := h (Pi.single j 1)
  have hPs : P j i = P i j := by rw [← Matrix.transpose_apply P i j, hP]
  have hRs : R j i = R i j := by rw [← Matrix.transpose_apply R i j, hR]
  rw [mulVec_add, mulVec_add, dotProduct_add, dotProduct_add, add_dotProduct, add_dotProduct,
    add_dotProduct, add_dotProduct, hq, hq, hq, hq, hq, hq, hq, hq] at h1
  rw [hq, hq] at h2 h3
  linarith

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

/-- Helper (no book label, l10:thm:lyapunov): for Hurwitz `A` and `Q = Qᵀ`, the equation
`AᵀP + PA = -Q` has at most one symmetric solution. -/
lemma lyapunov_unique_aux (A Q P P' : Matrix (Fin n) (Fin n) ℝ) (hA : IsHurwitz A)
    (hQ : Qᵀ = Q) (hP : Pᵀ = P) (hP' : P'ᵀ = P') (h : Aᵀ * P + P * A = -Q)
    (h' : Aᵀ * P' + P' * A = -Q) : P' = P :=
  eq_of_quadForm_eq hP' hP fun x => by
    rw [← (quadForm_integral_aux A P' Q hA hQ h' x).2, (quadForm_integral_aux A P Q hA hQ h x).2]

/-- Helper (no book label, l10:thm:lyapunov): for Hurwitz `A` and `Q > 0`, a symmetric solution
of `AᵀP + PA = -Q` is positive definite. -/
lemma posDef_of_lyapunov_aux (A P Q : Matrix (Fin n) (Fin n) ℝ) (hA : IsHurwitz A)
    (hP : Pᵀ = P) (hQ : Q.PosDef) (h : Aᵀ * P + P * A = -Q) : P.PosDef := by
  have hQs := transpose_eq_of_posSemidef hQ.posSemidef
  have hQx : ∀ y : Fin n → ℝ, 0 ≤ y ⬝ᵥ (Q *ᵥ y) := fun y => by
    simpa using (posSemidef_iff_dotProduct_mulVec.1 hQ.posSemidef).2 y
  have hnn : ∀ x, 0 ≤ x ⬝ᵥ (P *ᵥ x) := fun x => by
    rw [← (quadForm_integral_aux A P Q hA hQs h x).2]
    exact setIntegral_nonneg measurableSet_Ioi fun t _ => hQx _
  have hherm : P.IsHermitian := by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hP]
  have hpsd : P.PosSemidef :=
    posSemidef_iff_dotProduct_mulVec.2 ⟨hherm, fun x => by simpa using hnn x⟩
  refine posDef_iff_dotProduct_mulVec.2 ⟨hherm, fun x hx => ?_⟩
  rw [star_trivial]
  refine lt_of_le_of_ne (hnn x) fun h0 => ?_
  have hPx : P *ᵥ x = 0 := hpsd.dotProduct_mulVec_zero_iff.1 (by rw [star_trivial, ← h0])
  have hq := (posDef_iff_dotProduct_mulVec.1 hQ).2 hx
  rw [star_trivial] at hq
  have h1 : x ⬝ᵥ ((Aᵀ * P + P * A) *ᵥ x) = 0 := by
    rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, hPx, mulVec_zero,
      dotProduct_zero, zero_add, dotProduct_mulVec, ← mulVec_transpose, hP, hPx,
      zero_dotProduct]
  rw [h, neg_mulVec, dotProduct_neg] at h1
  linarith

/-- Helper (no book label, l10:thm:lyapunov): if `AᵀP + PA = -I` with `P > 0`, the origin of
`ẋ = Ax` is asymptotically stable. -/
lemma isAsymptoticallyStable_linear_of_lyapunov_aux (A P : Matrix (Fin n) (Fin n) ℝ)
    (hP : P.PosDef) (hPQ : Aᵀ * P + P * A = -1) :
    IsAsymptoticallyStable (fun y => A *ᵥ y) Set.univ := by
  have hPs := transpose_eq_of_posSemidef hP.posSemidef
  have hex : ∀ R : Matrix (Fin n) (Fin n) ℝ, Rᵀ = R →
      ∃ e : Fin n → ℝ, R.charpoly = ∏ i, (Polynomial.X - Polynomial.C (e i)) := by
    intro R hR
    obtain ⟨q, e, hqo, heig⟩ := exists_orthonormal_eigenvectors_of_symm R hR
    set M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r j => q j r
    have hMM : Mᵀ * M = 1 := (cols_transpose_mul_self_eq_one_iff q).mpr hqo
    have hRM : R = M * diagonal e * Mᵀ := eq_cols_mul_diagonal_mul_transpose R q e hqo heig
    refine ⟨e, ?_⟩
    rw [hRM, charpoly_mul_comm, ← Matrix.mul_assoc, hMM, Matrix.one_mul, charpoly_diagonal]
  obtain ⟨eP, heP⟩ := hex P hPs
  obtain ⟨e1, he1⟩ := hex 1 transpose_one
  obtain ⟨⟨M, μ, hM, hμ, hb⟩, -⟩ :=
    isGloballyExponentiallyStable_linear_of_lyapunov_eq A P 1 hP hPQ eP e1 heP he1 Matrix.PosDef.one
  have hb' : ∀ x : ℝ → Fin n → ℝ, IsODESolutionOn (fun y => A *ᵥ y) Set.univ (Set.Ici 0) x →
      ∀ t, 0 ≤ t → Real.sqrt (x t ⬝ᵥ x t) ≤
        M * Real.exp (-μ * t) * Real.sqrt (x 0 ⬝ᵥ x 0) := fun x hx t ht =>
    (hb (x 0)).2 x hx rfl t ht
  refine ⟨isLyapunovStable_linear_of_sol_bound A M (by linarith) fun x hx t ht => ?_, 1, one_pos,
    fun x₀ _ => ⟨(hb x₀).1, fun x hx h0 => ?_⟩⟩
  · have he : Real.exp (-μ * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have hn := Real.sqrt_nonneg (x 0 ⬝ᵥ x 0)
    calc _ ≤ M * Real.exp (-μ * t) * Real.sqrt (x 0 ⬝ᵥ x 0) := hb' x hx t ht
      _ ≤ M * 1 * Real.sqrt (x 0 ⬝ᵥ x 0) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by linarith)) hn
      _ = M * Real.sqrt (x 0 ⬝ᵥ x 0) := by ring
  · have hlim : Tendsto (fun t => M * Real.exp (-μ * t) * Real.sqrt (x 0 ⬝ᵥ x 0)) atTop
        (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => Real.exp (-μ * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
      simpa using (h1.const_mul M).mul_const (Real.sqrt (x 0 ⬝ᵥ x 0))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun t => Real.sqrt_nonneg _) ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact hb' x hx t ht

/-- Helper (no book label, l10:thm:eigen): if `A` is Hurwitz, the origin of `ẋ = Ax` is
asymptotically stable. -/
lemma isAsymptoticallyStable_linear_of_isHurwitz (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : IsHurwitz A) : IsAsymptoticallyStable (fun y => A *ᵥ y) Set.univ := by
  obtain ⟨-, hsym, heq⟩ := lyapunov_integral_aux A 1 hA transpose_one
  exact isAsymptoticallyStable_linear_of_lyapunov_aux A _
    (posDef_of_lyapunov_aux A _ 1 hA hsym Matrix.PosDef.one heq) heq

/-- `l10:thm:lyapunov` (part: equivalence) The origin of `ẋ = Ax` is asymptotically stable iff
for every `Q = Qᵀ > 0` there is a unique `P = Pᵀ` with `AᵀP + PA = -Q`, and this `P` is positive
definite.
DECISION: `Q.PosDef` includes symmetry; uniqueness among symmetric solutions. -/
private theorem isAsymptoticallyStable_linear_iff_lyapunov_eq (A : Matrix (Fin n) (Fin n) ℝ) :
    IsAsymptoticallyStable (fun y => A *ᵥ y) Set.univ ↔
      ∀ Q : Matrix (Fin n) (Fin n) ℝ, Q.PosDef →
        ∃ P : Matrix (Fin n) (Fin n) ℝ, (Pᵀ = P ∧ Aᵀ * P + P * A = -Q) ∧ P.PosDef ∧
          ∀ P' : Matrix (Fin n) (Fin n) ℝ, P'ᵀ = P' → Aᵀ * P' + P' * A = -Q → P' = P := by
  constructor
  · intro h Q hQ
    have hA := isHurwitz_of_isAsymptoticallyStable A h
    have hQs : Qᵀ = Q := transpose_eq_of_posSemidef hQ.posSemidef
    obtain ⟨-, hsym, heq⟩ := lyapunov_integral_aux A Q hA hQs
    exact ⟨_, ⟨hsym, heq⟩, posDef_of_lyapunov_aux A _ Q hA hsym hQ heq,
      fun P' hP' hP'eq => lyapunov_unique_aux A Q _ P' hA hQs hsym hP' heq hP'eq⟩
  · intro h
    obtain ⟨P, ⟨-, hPQ⟩, hP, -⟩ := h 1 Matrix.PosDef.one
    exact isAsymptoticallyStable_linear_of_lyapunov_aux A P hP hPQ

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

/-- `l10:pro:instability` Suppose `P = Pᵀ` satisfies `AᵀP + PA = -Q` with `Q > 0`, and `P` has a
negative eigenvalue. Then the origin of `ẋ = Ax` is unstable; in fact there are initial states
arbitrarily close to the origin whose trajectories satisfy `‖x(t)‖₂ → ∞`.
DECISION: "a negative eigenvalue" is a real `μ < 0` in `spectrum ℂ (complexify P)`; "arbitrarily
close":
in every ball `‖x₀‖₂ < δ`, with a solution from `x₀` and every solution from it unbounded. -/
private theorem not_isLyapunovStable_linear_of_lyapunov_eq (A P Q : Matrix (Fin n) (Fin n) ℝ)
    (hP : Pᵀ = P) (hQ : Q.PosDef)
    (hPQ : Aᵀ * P + P * A = -Q)
    (hneg : ∃ μ : ℝ, μ < 0 ∧ (μ : ℂ) ∈ spectrum ℂ (complexify P)) :
    ¬ IsLyapunovStable (fun y => A *ᵥ y) Set.univ ∧
    ∀ δ : ℝ, 0 < δ → ∃ x₀ : Fin n → ℝ, Real.sqrt (x₀ ⬝ᵥ x₀) < δ ∧
      (∃ x, IsODESolutionOn (fun y => A *ᵥ y) Set.univ (Set.Ici 0) x ∧ x 0 = x₀) ∧
      ∀ x, IsODESolutionOn (fun y => A *ᵥ y) Set.univ (Set.Ici 0) x → x 0 = x₀ →
        Tendsto (fun t => Real.sqrt (x t ⬝ᵥ x t)) atTop atTop := by
  obtain ⟨μ, hμ, hspec⟩ := hneg
  obtain ⟨v, hv0, hv⟩ := exists_eigvec_of_ofReal_mem_spectrum P μ hspec
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exact absurd (Subsingleton.elim v 0) hv0
    · exact h
  have hQs : Qᵀ = Q := transpose_eq_of_posSemidef hQ.posSemidef
  obtain ⟨eP, heP⟩ := exists_charpoly_eq_prod_of_symm P hP
  obtain ⟨eQ, heQ⟩ := exists_charpoly_eq_prod_of_symm Q hQs
  have hbP := quadForm_bounds_of_charpoly_eq_prod P hP eP heP
  have hbQ := quadForm_bounds_of_charpoly_eq_prod Q hQs eQ heQ
  have hqmin := ciInf_pos_of_forall_pos hn eQ ((definite_eigenvalue_test Q hQs eQ heQ).1.1 hQ)
  set K := |⨅ i, eP i| + 1
  have hK : 0 < K := by positivity
  have hVK : ∀ y : Fin n → ℝ, -(y ⬝ᵥ (P *ᵥ y)) ≤ K * (y ⬝ᵥ y) := fun y => by
    have h1 := (hbP y).1
    have h2 := dotProduct_self_nonneg_real y
    have h3 := neg_abs_le (⨅ i, eP i)
    nlinarith
  set c := (⨅ i, eQ i) / K
  have hc : 0 < c := div_pos hqmin hK
  -- every solution from a state with `V < 0` grows without bound
  have hgrow : ∀ x : ℝ → Fin n → ℝ, IsODESolutionOn (fun y => A *ᵥ y) Set.univ (Set.Ici 0) x →
      x 0 ⬝ᵥ (P *ᵥ x 0) < 0 → Tendsto (fun t => Real.sqrt (x t ⬝ᵥ x t)) atTop atTop := by
    intro x hx hV0
    have hV : ∀ t, 0 ≤ t → x t ⬝ᵥ (P *ᵥ x t) ≤ Real.exp (-(-c) * t) * (x 0 ⬝ᵥ (P *ᵥ x 0)) := by
      refine le_exp_mul_of_deriv_le_neg_mul (fun s => x s ⬝ᵥ (P *ᵥ x s))
        (fun s => x s ⬝ᵥ ((Aᵀ * P + P * A) *ᵥ x s)) (-c)
        (fun s hs => hasDerivWithinAt_quadForm_linear A P hP (hx s hs).2) (fun s _ => ?_)
      simp only [hPQ, neg_mulVec, dotProduct_neg, neg_neg]
      have hq := (hbQ (x s)).1
      have hk := hVK (x s)
      have : c * (K * (x s ⬝ᵥ x s)) = (⨅ i, eQ i) * (x s ⬝ᵥ x s) := by
        simp only [c]; field_simp
      nlinarith
    have hlow : Tendsto (fun t => Real.exp (c * t) * (-(x 0 ⬝ᵥ (P *ᵥ x 0))) / K) atTop atTop :=
      ((Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hc)).atTop_mul_const
        (by linarith)).atTop_div_const hK
    refine Real.tendsto_sqrt_atTop.comp (tendsto_atTop_mono' _ ?_ hlow)
    filter_upwards [eventually_ge_atTop 0] with t ht
    have h1 := hV t ht
    have h2 := hVK (x t)
    rw [neg_neg] at h1
    rw [div_le_iff₀ hK]
    nlinarith
  have hvv : 0 < v ⬝ᵥ v := by
    rcases (dotProduct_self_nonneg_real v).lt_or_eq with h | h
    · exact h
    · exact absurd (dotProduct_self_eq_zero.1 h.symm) hv0
  have hsmall : ∀ δ : ℝ, 0 < δ → ∃ x₀ : Fin n → ℝ, Real.sqrt (x₀ ⬝ᵥ x₀) < δ ∧
      (∃ x, IsODESolutionOn (fun y => A *ᵥ y) Set.univ (Set.Ici 0) x ∧ x 0 = x₀) ∧
      ∀ x, IsODESolutionOn (fun y => A *ᵥ y) Set.univ (Set.Ici 0) x → x 0 = x₀ →
        Tendsto (fun t => Real.sqrt (x t ⬝ᵥ x t)) atTop atTop := by
    intro δ hδ
    have hr := Real.sqrt_pos.2 hvv
    set s := δ / (2 * Real.sqrt (v ⬝ᵥ v))
    have hs : 0 < s := by positivity
    refine ⟨s • v, ?_, ⟨_, isODESolutionOn_linear_expm A (s • v), by simp⟩,
      fun x hx h0 => hgrow x hx ?_⟩
    · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
        Real.sqrt_mul (mul_self_nonneg s), Real.sqrt_mul_self hs.le]
      have : s * Real.sqrt (v ⬝ᵥ v) = δ / 2 := by simp only [s]; field_simp
      linarith
    · have : s * (s * (μ * (v ⬝ᵥ v))) < 0 :=
        mul_neg_of_pos_of_neg hs (mul_neg_of_pos_of_neg hs (mul_neg_of_neg_of_pos hμ hvv))
      rw [h0, mulVec_smul, hv]
      convert this using 1
      simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
  refine ⟨fun hst => ?_, hsmall⟩
  obtain ⟨δ, hδ, hb⟩ := hst 1 one_pos
  obtain ⟨x₀, hx₀, ⟨x, hx, h0⟩, htend⟩ := hsmall δ hδ
  obtain ⟨t, ht⟩ := ((htend x hx h0).eventually (eventually_gt_atTop 1)).and
    (eventually_ge_atTop 0) |>.exists
  have := (hb x₀ hx₀).2 x hx h0 t ht.2
  linarith [ht.1]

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

/-- Helper (no book label, l10:thm:indirect): a `C¹` vector field on an open set is locally
Lipschitz there. -/
lemma locallyLipschitzOn_of_contDiffOn {D : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → Fin n → ℝ}
    (hD : IsOpen D) (hf : ContDiffOn ℝ 1 f D) : LocallyLipschitzOn D f := by
  intro x hx
  obtain ⟨K, t, ht, hK⟩ := ((hf x hx).contDiffAt (hD.mem_nhds hx)).exists_lipschitzOnWith
  exact ⟨K, t, nhdsWithin_le_nhds ht, hK⟩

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

open Set in
/-- Helper (no book label, l10:thm:indirect): a local trap. If `V̇ ≤ 0` on an open `B` containing
the closed Euclidean ball of radius `ρ`, `V ≥ m` on the sphere of radius `ρ`, and a solution in `D`
starts inside the ball with `V < m`, it stays inside the open ball of radius `ρ` for all `t ≥ 0`. -/
lemma sqrt_dotProduct_lt_of_lyapunov_local {f : (Fin n → ℝ) → Fin n → ℝ}
    {D B : Set (Fin n → ℝ)} {V : (Fin n → ℝ) → ℝ} (hB : IsOpen B)
    (hV : DifferentiableOn ℝ V B) (hVdot : ∀ x ∈ B, fderiv ℝ V x (f x) ≤ 0) {ρ m : ℝ}
    (hρB : ∀ x : Fin n → ℝ, Real.sqrt (x ⬝ᵥ x) ≤ ρ → x ∈ B)
    (hm : ∀ x : Fin n → ℝ, Real.sqrt (x ⬝ᵥ x) = ρ → m ≤ V x) {x : ℝ → Fin n → ℝ}
    (hx : IsODESolutionOn f D (Ici 0) x) (hx0 : V (x 0) < m)
    (hx0' : Real.sqrt (x 0 ⬝ᵥ x 0) < ρ) :
    ∀ t, 0 ≤ t → Real.sqrt (x t ⬝ᵥ x t) < ρ := by
  set e : (Fin n → ℝ) → ℝ := fun y => Real.sqrt (y ⬝ᵥ y)
  intro t ht
  by_contra hlt
  replace hlt : ρ ≤ e (x t) := le_of_not_gt hlt
  have hxc : ContinuousOn (fun s => e (x s)) (Icc 0 t) :=
    continuous_sqrt_dotProduct.comp_continuousOn fun s hs =>
      ((hx s hs.1).2.continuousWithinAt).mono Icc_subset_Ici_self
  set S := {s ∈ Icc 0 t | ρ ≤ e (x s)}
  have hSc : IsCompact S :=
    isCompact_Icc.of_isClosed_subset (hxc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
      fun s hs => hs.1
  have hSne : S.Nonempty := ⟨t, ⟨ht, le_rfl⟩, hlt⟩
  obtain ⟨τ, hτS, hτmin⟩ := hSc.exists_isLeast hSne
  have hτ0 : 0 ≤ τ := hτS.1.1
  have hτt : τ ≤ t := hτS.1.2
  obtain ⟨s, hs, hsρ⟩ := intermediate_value_Icc hτ0 (hxc.mono (Icc_subset_Icc le_rfl hτt))
    ⟨hx0'.le, hτS.2⟩
  have hsτ : s = τ := le_antisymm hs.2 (hτmin ⟨⟨hs.1, hs.2.trans hτt⟩, hsρ.ge⟩)
  subst hsτ
  have hle : ∀ u ∈ Icc 0 s, e (x u) ≤ ρ := fun u hu => by
    rcases hu.2.lt_or_eq with h | rfl
    · by_contra h'
      exact absurd (hτmin ⟨⟨hu.1, hu.2.trans hτt⟩, (lt_of_not_ge h').le⟩) (not_le.2 h)
    · exact hsρ.le
  have hanti := antitoneOn_comp_solution_Icc hB hV hVdot (a := 0) (b := s) (x := x)
    (fun u hu => ⟨hρB _ (hle u hu), (hx u hu.1).2.mono Icc_subset_Ici_self⟩)
    ⟨le_rfl, hτ0⟩ ⟨hτ0, le_rfl⟩ hτ0
  exact absurd (hm _ hsρ) (not_le.2 (lt_of_le_of_lt hanti hx0))

/-- Helper (no book label, l10:thm:indirect): if `AᵀP + PA = -I` for the Jacobian `A` of a `C¹`
vector field `f` with `f(0) = 0`, then near the origin `V(x) = xᵀPx` satisfies
`V̇(x) ≤ -½‖x‖₂²`. -/
lemma exists_lieDeriv_quadForm_le_of_linearization {D : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → Fin n → ℝ} {A P : Matrix (Fin n) (Fin n) ℝ} (hD : IsOpen D)
    (h0 : (0 : Fin n → ℝ) ∈ D) (hf : ContDiffOn ℝ 1 f D) (hf0 : f 0 = 0)
    (hA : A = jacX (fun x (_ : Fin 0 → ℝ) => f x) 0 0) (hP : Pᵀ = P)
    (hPA : Aᵀ * P + P * A = -1) :
    ∃ η : ℝ, 0 < η ∧ ∀ x : Fin n → ℝ, Real.sqrt (x ⬝ᵥ x) < η →
      x ∈ D ∧ lieDeriv (fun y => y ⬝ᵥ (P *ᵥ y)) f x ≤ -(1 / 2) * (x ⬝ᵥ x) := by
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
    rw [dist_zero_right]; exact (norm_le_sqrt_dotProduct x).trans_lt hx
  obtain ⟨hgx, hxD⟩ := hrP hxr
  refine ⟨hxD, ?_⟩
  set g := f x - A *ᵥ x
  have hg : ‖g‖ ≤ ε * Real.sqrt (x ⬝ᵥ x) := by
    have : g = f x - f 0 - fderiv ℝ f 0 (x - 0) := by
      simp only [g, hf0, sub_zero, hAv]
    rw [this]
    refine hgx.trans ?_
    rw [sub_zero]
    exact mul_le_mul_of_nonneg_left (norm_le_sqrt_dotProduct x) hε.le
  have hfx : f x = A *ᵥ x + g := by simp [g]
  have hxx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  set e := Real.sqrt (x ⬝ᵥ x)
  have he2 : e * e = x ⬝ᵥ x := Real.mul_self_sqrt hxx
  have hge : ∀ i, |g i| ≤ ε * e := fun i => (norm_le_pi_norm g i).trans hg
  have hxe : ∀ i, |x i| ≤ e := abs_apply_le_sqrt_dotProduct x
  have h1 := abs_dotProduct_mulVec_le P g x (ε * e) e hge hxe
  have h2 := abs_dotProduct_mulVec_le P x g e (ε * e) hxe hge
  have hlin : (A *ᵥ x) ⬝ᵥ (P *ᵥ x) + x ⬝ᵥ (P *ᵥ (A *ᵥ x)) = -(x ⬝ᵥ x) := by
    have := (lieDeriv_quadForm_linear A P hP).1 x
    rw [lieDeriv_quadForm, hPA] at this
    rw [this, neg_mulVec, one_mulVec, dotProduct_neg]
  rw [lieDeriv_quadForm, hfx, add_dotProduct, mulVec_add, dotProduct_add]
  have hCε : C * ε ≤ 1 / 4 := by
    simp only [ε]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hsum : g ⬝ᵥ (P *ᵥ x) + x ⬝ᵥ (P *ᵥ g) ≤ 1 / 2 * (x ⬝ᵥ x) := by
    have e1 := (le_abs_self _).trans h1
    have e2 := (le_abs_self _).trans h2
    have : C * (ε * e) * e + C * e * (ε * e) = 2 * (C * ε) * (e * e) := by ring
    have hee : 0 ≤ e * e := mul_self_nonneg e
    nlinarith
  linarith

open Set in
open Polynomial (X C) in
/-- `l10:thm:indirect` Let `f : D → ℝⁿ` be continuously differentiable on an open `D ∋ 0` with
`f(0) = 0`, and `A = ∂f/∂x(0)`. If every eigenvalue of `A` has negative real part, the origin of
`ẋ = f(x)` is exponentially stable. More precisely, if `P > 0` solves `AᵀP + PA = -I`, there is
`η > 0` such that `V(x) = xᵀPx` satisfies `V̇(x) ≤ -½‖x‖₂²` on the ball `B_η`, and
`‖x(t)‖₂ ≤ √(λ_max(P)/λ_min(P)) e^{-t/(4λ_max(P))} ‖x(0)‖₂` for every trajectory that starts
sufficiently close to the origin.
DECISION: approved `conv-nonlinear-autonomous` with `ContDiffOn ℝ 1 f D` (the theorem's
hypothesis) in place of local Lipschitz continuity; `A` the approved `jacX` with no input; the
ball `B_η` lies in `D` (the proof chooses it so); "sufficiently close" is a neighborhood `U ∈ 𝓝 0`
on which solutions exist and every solution obeys the bound (as Ch. 9 `lyapunov_exponential`).
Proof: `l09:thm:es` (`isExponentiallyStable_of_lyapunov`) on a small ball where
`V̇(x) ≤ -½‖x‖₂²`; solutions in `D` from a small sublevel set stay in that ball. -/
private theorem lyapunov_indirect_method (D : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hD : IsOpen D) (h0 : (0 : Fin n → ℝ) ∈ D)
    (hf : ContDiffOn ℝ 1 f D) (hf0 : f 0 = 0)
    (hA : A = jacX (fun x (_ : Fin 0 → ℝ) => f x) 0 0)
    (hHur : ∀ lam ∈ spectrum ℂ (complexify A), lam.re < 0) :
    IsExponentiallyStable f D ∧
    ∀ (P : Matrix (Fin n) (Fin n) ℝ) (lamP : Fin n → ℝ), P.PosDef → Aᵀ * P + P * A = -1 →
      P.charpoly = ∏ i, (X - C (lamP i)) →
      (∃ η : ℝ, 0 < η ∧ ∀ x : Fin n → ℝ, Real.sqrt (x ⬝ᵥ x) < η →
        x ∈ D ∧ lieDeriv (fun y => y ⬝ᵥ (P *ᵥ y)) f x ≤ -(1 / 2) * (x ⬝ᵥ x)) ∧
      ∃ U ∈ 𝓝 (0 : Fin n → ℝ), ∀ x₀ ∈ U,
        (∃ x, IsODESolutionOn f D (Set.Ici 0) x ∧ x 0 = x₀) ∧
        ∀ x, IsODESolutionOn f D (Set.Ici 0) x → x 0 = x₀ → ∀ t, 0 ≤ t →
          Real.sqrt (x t ⬝ᵥ x t) ≤ Real.sqrt ((⨆ i, lamP i) / (⨅ i, lamP i)) *
            Real.exp (-(t / (4 * ⨆ i, lamP i))) * Real.sqrt (x₀ ⬝ᵥ x₀) := by
  have hfL : LocallyLipschitzOn D f := locallyLipschitzOn_of_contDiffOn hD hf
  have key : ∀ (P : Matrix (Fin n) (Fin n) ℝ) (lamP : Fin n → ℝ), P.PosDef →
      Aᵀ * P + P * A = -1 → P.charpoly = ∏ i, (X - C (lamP i)) →
      ((∃ η : ℝ, 0 < η ∧ ∀ x : Fin n → ℝ, Real.sqrt (x ⬝ᵥ x) < η →
        x ∈ D ∧ lieDeriv (fun y => y ⬝ᵥ (P *ᵥ y)) f x ≤ -(1 / 2) * (x ⬝ᵥ x)) ∧
      ∃ U ∈ 𝓝 (0 : Fin n → ℝ), ∀ x₀ ∈ U,
        (∃ x, IsODESolutionOn f D (Set.Ici 0) x ∧ x 0 = x₀) ∧
        ∀ x, IsODESolutionOn f D (Set.Ici 0) x → x 0 = x₀ → ∀ t, 0 ≤ t →
          Real.sqrt (x t ⬝ᵥ x t) ≤ Real.sqrt ((⨆ i, lamP i) / (⨅ i, lamP i)) *
            Real.exp (-(t / (4 * ⨆ i, lamP i))) * Real.sqrt (x₀ ⬝ᵥ x₀)) ∧
      IsExponentiallyStable f D := by
    intro P lamP hP hPA hlam
    have hPs : Pᵀ = P := transpose_eq_of_posSemidef hP.posSemidef
    have hηex := exists_lieDeriv_quadForm_le_of_linearization hD h0 hf hf0 hA hPs hPA
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hconst : ∀ x₀ : Fin 0 → ℝ, IsODESolutionOn f D (Ici 0) (fun _ => x₀) := fun x₀ t _ =>
        ⟨Subsingleton.elim (0 : Fin 0 → ℝ) x₀ ▸ h0, by
          rw [Subsingleton.elim (f x₀) 0]; exact hasDerivWithinAt_const _ _ _⟩
      refine ⟨⟨hηex, univ, univ_mem, fun x₀ _ => ⟨⟨_, hconst x₀, rfl⟩, fun x _ _ t _ => ?_⟩⟩,
        1, 1, 1, le_rfl, one_pos, one_pos, fun x₀ _ => ⟨⟨_, hconst x₀, rfl⟩, fun x _ _ t _ => ?_⟩⟩
      · rw [sqrt_dotProduct_fin_zero, sqrt_dotProduct_fin_zero, mul_zero]
      · rw [sqrt_dotProduct_fin_zero, sqrt_dotProduct_fin_zero, mul_zero]
    obtain ⟨η, hη, hηP⟩ := hηex
    have hb := quadForm_bounds_of_charpoly_eq_prod P hPs lamP hlam
    have hlpos := (definite_eigenvalue_test P hPs lamP hlam).1.1 hP
    have hmin := ciInf_pos_of_forall_pos hn lamP hlpos
    have hmax : 0 < ⨆ i, lamP i := hmin.trans_le (ciInf_le_ciSup_fin hn lamP)
    set V : (Fin n → ℝ) → ℝ := fun y => y ⬝ᵥ (P *ᵥ y) with hVdef
    set e : (Fin n → ℝ) → ℝ := fun y => Real.sqrt (y ⬝ᵥ y) with hedef
    set D' := {x : Fin n → ℝ | e x < η}
    have hD' : IsOpen D' := isOpen_lt continuous_sqrt_dotProduct continuous_const
    have hD'D : D' ⊆ D := fun x hx => (hηP x hx).1
    have h0' : (0 : Fin n → ℝ) ∈ D' := by simp [D', e, hη]
    have hVc : ContDiff ℝ 1 V := by simp only [V, dotProduct, mulVec]; fun_prop
    have hxx : ∀ x : Fin n → ℝ, 0 ≤ x ⬝ᵥ x := fun x =>
      Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
    have hpos : ∀ x : Fin n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ x := fun x hx =>
      lt_of_le_of_ne (hxx x) fun h => hx (dotProduct_self_eq_zero.1 h.symm)
    have hVdotD' : ∀ x ∈ D', lieDeriv V f x ≤ -(1 / 2) * (x ⬝ᵥ x) := fun x hx => (hηP x hx).2
    have hVdot0 : ∀ x ∈ D', lieDeriv V f x ≤ 0 := fun x hx =>
      (hVdotD' x hx).trans (by nlinarith [hxx x])
    have hES' := isExponentiallyStable_of_quadratic_bounds D' f V hD' h0'
      (hfL.mono hD'D) hf0 hVc.contDiffOn (by simp [V])
      (fun x _ hx => lt_of_lt_of_le (mul_pos hmin (hpos x hx)) (hb x).1) hVdot0
      (⨅ i, lamP i) (⨆ i, lamP i) (1 / 2) hmin hmax (by norm_num) (fun x _ => hb x) hVdotD'
    obtain ⟨U'', hU'', hU''b⟩ := exists_nhds_sqrt_dotProduct_le_of_quadratic_bounds D' f V hD' h0'
      (hfL.mono hD'D) hf0 hVc.contDiffOn (by simp [V])
      (fun x _ hx => lt_of_lt_of_le (mul_pos hmin (hpos x hx)) (hb x).1) hVdot0
      (⨅ i, lamP i) (⨆ i, lamP i) (1 / 2) hmin hmax (by norm_num) (fun x _ => hb x) hVdotD'
    obtain ⟨_M, _μ, δ₀, _hM, _hμ, hδ₀, hδ₀sol⟩ := id hES'
    set U' := U'' ∩ {x : Fin n → ℝ | Real.sqrt (x ⬝ᵥ x) < δ₀} with hU'def
    have hU' : U' ∈ 𝓝 (0 : Fin n → ℝ) := inter_mem hU''
      ((isOpen_lt continuous_sqrt_dotProduct continuous_const).mem_nhds (by simpa using hδ₀))
    have hU'sol := fun x₀ (hx₀ : x₀ ∈ U') => And.intro (hδ₀sol x₀ hx₀.2).1 (hU''b x₀ hx₀.1)
    set ρ := η / 2
    set m := (⨅ i, lamP i) * ρ ^ 2
    have hρB : ∀ x : Fin n → ℝ, Real.sqrt (x ⬝ᵥ x) ≤ ρ → x ∈ D' := fun x hx =>
      show e x < η by
        have : ρ < η := by simp only [ρ]; linarith
        simp only [e]; linarith
    have hm : ∀ x : Fin n → ℝ, Real.sqrt (x ⬝ᵥ x) = ρ → m ≤ V x := fun x hx => by
      have : x ⬝ᵥ x = ρ ^ 2 := by rw [← hx, Real.sq_sqrt (hxx x)]
      have := (hb x).1
      simp only [m, V]
      nlinarith
    have hstay : ∀ x, IsODESolutionOn f D (Ici 0) x → V (x 0) < m → e (x 0) < ρ →
        IsODESolutionOn f D' (Ici 0) x := fun x hx hV0 he0 t ht =>
      ⟨hρB _ (sqrt_dotProduct_lt_of_lyapunov_local hD'
        (hVc.differentiable one_ne_zero).differentiableOn hVdot0 hρB hm hx hV0 he0 t ht).le,
        (hx t ht).2⟩
    have hW : {x | V x < m} ∩ {x | e x < ρ} ∈ 𝓝 (0 : Fin n → ℝ) :=
      ((isOpen_lt hVc.continuous continuous_const).inter
        (isOpen_lt continuous_sqrt_dotProduct continuous_const)).mem_nhds
          ⟨by simp only [mem_ofPred_eq, V, m, mulVec_zero, dotProduct_zero]; positivity,
            by simp only [mem_ofPred_eq, dotProduct_zero, Real.sqrt_zero, ρ]; positivity⟩
    have hsol : ∀ x₀ ∈ {x | V x < m} ∩ {x | e x < ρ}, ∀ x, IsODESolutionOn f D (Ici 0) x →
        x 0 = x₀ → IsODESolutionOn f D' (Ici 0) x := fun x₀ hx₀ x hx hx0 =>
      hstay x hx (by rw [hx0]; exact hx₀.1) (by rw [hx0]; exact hx₀.2)
    have hmonoD : ∀ x, IsODESolutionOn f D' (Ici 0) x → IsODESolutionOn f D (Ici 0) x :=
      fun x hx t ht => ⟨hD'D (hx t ht).1, (hx t ht).2⟩
    have hexp : ∀ t : ℝ, -(1 / 2 / (2 * ⨆ i, lamP i)) * t = -(t / (4 * ⨆ i, lamP i)) :=
      fun t => by field_simp; ring
    refine ⟨⟨⟨η, hη, hηP⟩, U' ∩ ({x | V x < m} ∩ {x | e x < ρ}), inter_mem hU' hW,
      fun x₀ hx₀ => ⟨?_, fun x hx hx0 t ht => ?_⟩⟩, ?_⟩
    · obtain ⟨x, hx, hx0⟩ := (hU'sol x₀ hx₀.1).1
      exact ⟨x, hmonoD x hx, hx0⟩
    · have := (hU'sol x₀ hx₀.1).2 x (hsol x₀ hx₀.2 x hx hx0) hx0 t ht
      rwa [hexp] at this
    · obtain ⟨M, μ, δ₀, hM, hμ, hδ₀, hES⟩ := hES'
      obtain ⟨ρ', hρ', hρ'W⟩ := exists_sqrt_dotProduct_lt_subset hW
      refine ⟨M, μ, min δ₀ ρ', hM, hμ, lt_min hδ₀ hρ', fun x₀ hx₀ => ?_⟩
      have h1 := hES x₀ (hx₀.trans_le (min_le_left _ _))
      have hW0 := hρ'W x₀ (hx₀.trans_le (min_le_right _ _))
      refine ⟨?_, fun x hx hx0 t ht => h1.2 x (hsol x₀ hW0 x hx hx0) hx0 t ht⟩
      obtain ⟨x, hx, hx0⟩ := h1.1
      exact ⟨x, hmonoD x hx, hx0⟩
  obtain ⟨P, ⟨hPs, hPA⟩, hP, -⟩ := (isAsymptoticallyStable_linear_iff_lyapunov_eq A).1
    (isAsymptoticallyStable_linear_of_isHurwitz A ((isHurwitz_iff_forall_mem_spectrum A).2 hHur)) 1
      Matrix.PosDef.one
  obtain ⟨lamP, hlam⟩ := exists_charpoly_eq_prod_of_symm P hPs
  exact ⟨(key P lamP hP hPA hlam).2, fun P lamP hP hPA hlam => (key P lamP hP hPA hlam).1⟩

end S6

/-! ## From `Stability/LaSalle.lean` -/

section S7

open Set Filter Topology Matrix MeasureTheory intervalIntegral
open scoped Matrix
variable {n : ℕ}

/-- Helper (no book label, l10:thm:lasalle): `xᵀ(AᵀP + PA)x = 2(Ax)ᵀPx` for `P = Pᵀ`. -/
lemma dotProduct_lyap_mulVec (A P : Matrix (Fin n) (Fin n) ℝ) (hP : Pᵀ = P) (x : Fin n → ℝ) :
    x ⬝ᵥ ((Aᵀ * P + P * A) *ᵥ x) = 2 * ((A *ᵥ x) ⬝ᵥ (P *ᵥ x)) := by
  rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x Aᵀ,
    vecMul_transpose, dotProduct_mulVec x P (A *ᵥ x), ← mulVec_transpose, hP,
    dotProduct_comm (P *ᵥ x)]
  ring

/-- Helper (no book label, l10:thm:lasalle): `t ↦ cos(bt)u - sin(bt)v` solves `ẋ = Ax` when
`Au = -bv` and `Av = bu`. -/
lemma isODESolutionOn_eigen_rotation (A : Matrix (Fin n) (Fin n) ℝ) (b : ℝ) (u v : Fin n → ℝ)
    (hu : A *ᵥ u = -(b • v)) (hv : A *ᵥ v = b • u) :
    IsODESolutionOn (fun y => A *ᵥ y) Set.univ (Set.Ici 0)
      (fun t => Real.cos (b * t) • u - Real.sin (b * t) • v) := by
  intro t _
  refine ⟨Set.mem_univ _, HasDerivAt.hasDerivWithinAt ?_⟩
  have hb : HasDerivAt (fun s : ℝ => b * s) b t := by
    simpa using (hasDerivAt_id t).const_mul b
  have h := (hb.cos.smul_const u).sub (hb.sin.smul_const v)
  convert h using 1
  change A *ᵥ (Real.cos (b * t) • u - Real.sin (b * t) • v) = _
  rw [mulVec_sub, mulVec_smul, mulVec_smul, hu, hv]
  ext j
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  ring

/-- LaSalle's principle for `ẋ = Ax`: let `P = Pᵀ > 0` and `Q = Qᵀ ≥ 0` satisfy
`AᵀP + PA = -Q`. The origin of `ẋ = Ax` is asymptotically stable (`IsAsymptoticallyStable`) iff
the only solution on `[0, ∞)` with `Qx(t) = 0` for all `t ≥ 0` is `x ≡ 0`. ControlLib's
`ContinuousLinearMap.isHurwitz_toMatrix_of_lyapunov_nonpos` gives only the "if" direction, in
Krylov-kernel form.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 10.6. -/
@[blueprint "thm:isAsymptoticallyStable-linear-iff-lasalle"
  (title := "LaSalle's principle for linear systems")
  (statement := /-- Let $A, P, Q \in \mathbb{R}^{n\times n}$ with $P = P^{\mathsf{T}} > 0$,
    $Q = Q^{\mathsf{T}} \ge 0$ and
    \[
    A^{\mathsf{T}} P + PA = -Q .
    \]
    Then the origin of $\dot x = Ax$ on $\mathbb{R}^n$ is asymptotically stable
    (\cref{def:isAsymptoticallyStable}) if and only if every solution $x$ of $\dot x = Ax$ on
    $[0, \infty)$ (\cref{def:isODESolutionOn}) with $Qx(t) = 0$ for all $t \ge 0$ is
    $x(t) = 0$ for all $t \ge 0$.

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
    (\cref{def:stability-isHurwitz}), and the origin is asymptotically stable (Theorem~10.3).

    ($\Rightarrow$) Let $x$ be a solution with $Qx(t) = 0$ for all $t \ge 0$. Along it,
    $\frac{d}{dt}\bigl(x(t)^{\mathsf{T}} Px(t)\bigr) = -x(t)^{\mathsf{T}} Qx(t) = 0$, so
    $x(t)^{\mathsf{T}} Px(t) = x(0)^{\mathsf{T}} Px(0)$ for all $t \ge 0$. By linearity, the
    scaled solution $sx$ ($s > 0$ small) starts in the ball of attraction and tends to $0$, so
    $x(t) \to 0$ and the constant $x(0)^{\mathsf{T}} Px(0)$ is $0$. Since $P > 0$, $x(t) = 0$ for
    all $t \ge 0$. -/)]
theorem isAsymptoticallyStable_linear_iff_lasalle (A P Q : Matrix (Fin n) (Fin n) ℝ)
    (hP : P.PosDef) (hQ : Q.PosSemidef)
    (hPQ : Aᵀ * P + P * A = -Q) :
    IsAsymptoticallyStable (fun y => A *ᵥ y) Set.univ ↔
      ∀ x : ℝ → Fin n → ℝ, IsODESolutionOn (fun y => A *ᵥ y) Set.univ (Set.Ici 0) x →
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
  constructor
  · rintro ⟨-, δ, hδ, hatt⟩ x hx hQx t ht
    have hd : ∀ s, 0 ≤ s → HasDerivWithinAt (fun s => x s ⬝ᵥ (P *ᵥ x s)) 0 (Set.Ici s) s := by
      intro s hs
      have := hasDerivWithinAt_quadForm_linear A P hPs
        ((hx s hs).2.mono (Set.Ici_subset_Ici.2 hs))
      rwa [hPQ, neg_mulVec, hQx s hs, neg_zero, dotProduct_zero] at this
    have hc : ContinuousOn (fun s => x s ⬝ᵥ (P *ᵥ x s)) (Set.Ici 0) := fun s hs =>
      (hasDerivWithinAt_quadForm_linear A P hPs (hx s hs).2).continuousWithinAt
    have hconst : ∀ s, 0 ≤ s → x s ⬝ᵥ (P *ᵥ x s) = x 0 ⬝ᵥ (P *ᵥ x 0) := fun s hs =>
      constant_of_has_deriv_right_zero (hc.mono Set.Icc_subset_Ici_self)
        (fun r hr => hd r hr.1) s ⟨hs, le_rfl⟩
    -- the scaled solution `c • x` starts in the ball of attraction
    set r := Real.sqrt (x 0 ⬝ᵥ x 0)
    have hr := Real.sqrt_nonneg (x 0 ⬝ᵥ x 0)
    set c := δ / (2 * (r + 1))
    have hc0 : 0 < c := by positivity
    have hy : IsODESolutionOn (fun y => A *ᵥ y) Set.univ (Set.Ici 0) (fun s => c • x s) :=
      fun s hs => ⟨Set.mem_univ _, by
        have := (hx s hs).2.const_smul c
        change HasDerivWithinAt _ (A *ᵥ (c • x s)) _ _
        rw [mulVec_smul]; exact this⟩
    have hy0 : Real.sqrt ((c • x 0) ⬝ᵥ (c • x 0)) < δ := by
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
        Real.sqrt_mul (mul_self_nonneg c), Real.sqrt_mul_self hc0.le]
      calc c * r < c * (2 * (r + 1)) := mul_lt_mul_of_pos_left (by linarith) hc0
        _ = δ := by
          have : r + 1 ≠ 0 := by positivity
          simp only [c]; field_simp
    have htend := (hatt _ hy0).2 _ hy rfl
    obtain ⟨e, he⟩ := exists_charpoly_eq_prod_of_symm P hPs
    have hb := quadForm_bounds_of_charpoly_eq_prod P hPs e he
    have hlim : Tendsto (fun s => (⨆ i, e i) * Real.sqrt ((c • x s) ⬝ᵥ (c • x s)) ^ 2) atTop
        (𝓝 0) := by simpa using (htend.pow 2).const_mul (⨆ i, e i)
    have hV0 : c * c * (x 0 ⬝ᵥ (P *ᵥ x 0)) ≤ 0 := by
      refine ge_of_tendsto hlim ?_
      filter_upwards [eventually_ge_atTop 0] with s hs
      rw [Real.sq_sqrt (dotProduct_self_nonneg_real _), ← hconst s hs]
      have := (hb (c • x s)).2
      simpa [mulVec_smul, smul_dotProduct, dotProduct_smul, mul_assoc] using this
    by_contra hxt
    have h1 := hPpos _ hxt
    rw [hconst t ht] at h1
    nlinarith [mul_pos hc0 hc0]
  · intro hzero
    apply isAsymptoticallyStable_linear_of_isHurwitz A
    rw [isHurwitz_iff_forall_mem_spectrum]
    intro μ hμ
    obtain ⟨w, hw0, hw⟩ :=
      (exists_mulVec_eq_smul_iff_det (complexify A) μ).2 ((mem_spectrum_iff_det (complexify A) μ).1
          hμ)
    set u : Fin n → ℝ := fun j => (w j).re
    set v : Fin n → ℝ := fun j => (w j).im
    have hAu : A *ᵥ u = μ.re • u - μ.im • v := by
      ext j
      have := congrArg (fun z => (z j).re) hw
      simpa [u, v, complexify, mulVec, dotProduct, Complex.re_sum, Complex.mul_re] using this
    have hAv : A *ᵥ v = μ.im • u + μ.re • v := by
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
    have hku := dotProduct_lyap_mulVec A P hPs u
    have hkv := dotProduct_lyap_mulVec A P hPs v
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
    have hAu' : A *ᵥ u = -(μ.im • v) := by rw [hAu, zero_smul, zero_sub]
    have hAv' : A *ᵥ v = μ.im • u := by rw [hAv, zero_smul, add_zero]
    have h1 := hzero _ (isODESolutionOn_eigen_rotation A μ.im u v hAu' hAv')
      (fun t _ => by rw [mulVec_sub, mulVec_smul, mulVec_smul, hQu, hQv]; simp) 0 le_rfl
    have h2 := hzero _ (isODESolutionOn_eigen_rotation A μ.im v (-u) (by rw [hAv']; simp)
      (by rw [mulVec_neg, hAu']; simp))
      (fun t _ => by rw [mulVec_sub, mulVec_smul, mulVec_smul, mulVec_neg, hQu, hQv]; simp)
      0 le_rfl
    simp only [mul_zero, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, sub_zero] at h1 h2
    rcases huv with h | h
    · exact h h1
    · exact h h2

end S7

/-! ## From `Structure/BalancedTruncation.lean` -/

section S8

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix
variable {n m p : ℕ}
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

end S8

/-! ## From `Stability/Inertia.lean` -/

section S9

open Matrix Polynomial
open scoped Matrix ComplexConjugate
variable {n : ℕ}

end S9

/-! ## From `Stability/LTI.lean` -/

section S11

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix
variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Helper: `t ↦ e^{At}x₀` solves `ẋ = Ax` on `[0, ∞)`. -/
lemma isODESolutionOn_expm_mulVec (A : Matrix (Fin n) (Fin n) ℝ) (x₀ : Fin n → ℝ) :
    IsODESolutionOn (fun y => A *ᵥ y) Set.univ (Set.Ici 0) (fun t => NormedSpace.exp ((t : ℝ) • A)
        *ᵥ x₀) :=
  fun t _ => ⟨Set.mem_univ _, (((expm_deriv A).2.2.2.2 x₀).1 t).hasDerivWithinAt⟩

/-- Helper: every solution of `ẋ = Ax` on `[0, ∞)` is `x(t) = e^{At}x(0)` for `t ≥ 0`. -/
lemma eq_expm_mulVec_of_isODESolutionOn {A : Matrix (Fin n) (Fin n) ℝ} {x : ℝ → Fin n → ℝ}
    (hx : IsODESolutionOn (fun y => A *ᵥ y) Set.univ (Set.Ici 0) x) :
    ∀ t, 0 ≤ t → x t = NormedSpace.exp ((t : ℝ) • A) *ᵥ x 0 := by
  intro t ht
  set L : (Fin n → ℝ) →L[ℝ] Fin n → ℝ := (Matrix.mulVecLin A).toContinuousLinearMap
  have hL : ∀ s ∈ Set.Ico (0 : ℝ) t,
      LipschitzOnWith ‖L‖₊ ((fun _ (y : Fin n → ℝ) => A *ᵥ y) s) Set.univ :=
    fun _ _ => L.lipschitzWith.lipschitzOnWith
  have hxc : ContinuousOn x (Set.Icc 0 t) := fun s hs =>
    ((hx s hs.1).2.continuousWithinAt).mono Set.Icc_subset_Ici_self
  have hE := (expm_deriv A).2.2.2.2 (x 0)
  have h := ODE_solution_unique_of_mem_Icc_right (v := fun _ y => A *ᵥ y)
    (s := fun _ => Set.univ) (g := fun s => NormedSpace.exp ((s : ℝ) • A) *ᵥ x 0) hL hxc
    (fun s hs => (hx s hs.1).2.mono (Set.Ici_subset_Ici.2 hs.1)) (fun _ _ => trivial)
    (fun s _ => (hE.1 s).continuousAt.continuousWithinAt)
    (fun s _ => (hE.1 s).hasDerivWithinAt) (fun _ _ => trivial) hE.2.symm
  exact h ⟨ht, le_rfl⟩

/-- Helper: `‖c • v‖₂ = |c| ‖v‖₂` for Euclidean norms written as dot products. -/
lemma sqrt_dotProduct_smul (c : ℝ) (v : Fin n → ℝ) :
    Real.sqrt ((c • v) ⬝ᵥ (c • v)) = |c| * Real.sqrt (v ⬝ᵥ v) := by
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    Real.sqrt_mul (mul_self_nonneg c), Real.sqrt_mul_self_eq_abs]

/-- Helper: the Euclidean norm `√(v ⬝ᵥ v)` is nonnegative and vanishes only at `0`. -/
lemma sqrt_dotProduct_self_pos {v : Fin n → ℝ} (hv : v ≠ 0) : 0 < Real.sqrt (v ⬝ᵥ v) :=
  Real.sqrt_pos.2 (lt_of_le_of_ne (dotProduct_self_nonneg_real v)
    (Ne.symm (mt dotProduct_self_eq_zero.1 hv)))

/-- Helper: if `‖e^{At}x₀‖₂ ≤ M‖x₀‖₂` for all `x₀` and `t ≥ 0`, the origin of `ẋ = Ax` is
stable. -/
lemma isLyapunovStable_linear_of_bound (A : Matrix (Fin n) (Fin n) ℝ) (M : ℝ)
    (hM : ∀ x₀ : Fin n → ℝ, ∀ t, 0 ≤ t → Real.sqrt ((NormedSpace.exp ((t : ℝ) • A) *ᵥ x₀) ⬝ᵥ
        (NormedSpace.exp ((t : ℝ) • A) *ᵥ x₀)) ≤
      M * Real.sqrt (x₀ ⬝ᵥ x₀)) :
    IsLyapunovStable (fun y => A *ᵥ y) Set.univ := by
  intro ε hε
  have hK : 0 < |M| + 1 := by positivity
  refine ⟨ε / (|M| + 1), div_pos hε hK, fun x₀ hx₀ => ⟨⟨_, isODESolutionOn_expm_mulVec A x₀,
    by simp⟩, fun x hx h0 t ht => ?_⟩⟩
  rw [eq_expm_mulVec_of_isODESolutionOn hx t ht, h0]
  have hn := Real.sqrt_nonneg (x₀ ⬝ᵥ x₀)
  calc _ ≤ M * Real.sqrt (x₀ ⬝ᵥ x₀) := hM x₀ t ht
    _ ≤ (|M| + 1) * Real.sqrt (x₀ ⬝ᵥ x₀) :=
        mul_le_mul_of_nonneg_right ((le_abs_self M).trans (by linarith)) hn
    _ < (|M| + 1) * (ε / (|M| + 1)) := mul_lt_mul_of_pos_left hx₀ hK
    _ = ε := by field_simp

/-- Helper: if `‖e^{At}x₀‖₂ ≤ Me^{-μt}‖x₀‖₂` (`μ > 0`) for all `x₀` and `t ≥ 0`, the origin of
`ẋ = Ax` is asymptotically stable. -/
lemma isAsymptoticallyStable_linear_of_bound (A : Matrix (Fin n) (Fin n) ℝ) (M μ : ℝ)
    (hμ : 0 < μ)
    (hM : ∀ x₀ : Fin n → ℝ, ∀ t, 0 ≤ t → Real.sqrt ((NormedSpace.exp ((t : ℝ) • A) *ᵥ x₀) ⬝ᵥ
        (NormedSpace.exp ((t : ℝ) • A) *ᵥ x₀)) ≤
      M * Real.exp (-μ * t) * Real.sqrt (x₀ ⬝ᵥ x₀)) :
    IsAsymptoticallyStable (fun y => A *ᵥ y) Set.univ := by
  refine ⟨isLyapunovStable_linear_of_bound A |M| fun x₀ t ht => ?_, 1, one_pos, fun x₀ _ =>
    ⟨⟨_, isODESolutionOn_expm_mulVec A x₀, by simp⟩, fun x hx h0 => ?_⟩⟩
  · have he : Real.exp (-μ * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have hn := Real.sqrt_nonneg (x₀ ⬝ᵥ x₀)
    calc _ ≤ M * Real.exp (-μ * t) * Real.sqrt (x₀ ⬝ᵥ x₀) := hM x₀ t ht
      _ ≤ |M| * Real.sqrt (x₀ ⬝ᵥ x₀) := by
        refine mul_le_mul_of_nonneg_right ?_ hn
        calc M * Real.exp (-μ * t) ≤ |M| * Real.exp (-μ * t) :=
              mul_le_mul_of_nonneg_right (le_abs_self M) (Real.exp_pos _).le
          _ ≤ |M| * 1 := mul_le_mul_of_nonneg_left he (abs_nonneg M)
          _ = |M| := mul_one _
  · have hlim : Tendsto (fun t => M * Real.exp (-μ * t) * Real.sqrt (x₀ ⬝ᵥ x₀)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => Real.exp (-μ * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
      simpa using (h1.const_mul M).mul_const (Real.sqrt (x₀ ⬝ᵥ x₀))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun t => Real.sqrt_nonneg _) ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [eq_expm_mulVec_of_isODESolutionOn hx t ht, h0]
    exact hM x₀ t ht

/-- Helper: an entrywise bound `|Fᵢⱼ| ≤ c` gives `‖Fx‖₂ ≤ √n(nc)‖x‖₂`. -/
lemma sqrt_mulVec_le_of_abs_le {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (hF : ∀ i j, |F i j| ≤ c) (x : Fin n → ℝ) :
    Real.sqrt ((F *ᵥ x) ⬝ᵥ (F *ᵥ x)) ≤ Real.sqrt n * (n * c) * Real.sqrt (x ⬝ᵥ x) := by
  have hx := norm_le_sqrt_dotProduct_self x
  have hc : ∀ i : Fin n, 0 ≤ c := fun i => (abs_nonneg _).trans (hF i i)
  have hsup : ‖F *ᵥ x‖ ≤ n * c * Real.sqrt (x ⬝ᵥ x) := by
    refine (pi_norm_le_iff_of_nonneg (by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h; simp
      · have := hc ⟨0, h⟩; positivity)).2 fun i => ?_
    rw [Real.norm_eq_abs, mulVec, dotProduct]
    calc |∑ j, F i j * x j| ≤ ∑ j, |F i j * x j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin n, c * Real.sqrt (x ⬝ᵥ x) := Finset.sum_le_sum fun j _ => by
          rw [abs_mul]
          exact mul_le_mul (hF i j) (((Real.norm_eq_abs _).symm ▸ norm_le_pi_norm x j).trans hx)
            (abs_nonneg _) (hc i)
      _ = n * c * Real.sqrt (x ⬝ᵥ x) := by simp; ring
  calc _ ≤ Real.sqrt n * ‖F *ᵥ x‖ := sqrt_dotProduct_self_le_sqrt_card_mul_norm _
    _ ≤ Real.sqrt n * (n * c * Real.sqrt (x ⬝ᵥ x)) :=
        mul_le_mul_of_nonneg_left hsup (Real.sqrt_nonneg _)
    _ = _ := by ring

/-- Helper: under a bound `‖e^{At}x₀‖₂ ≤ Me^{-μt}‖x₀‖₂` (`μ > 0`), every solution of `ẋ = Ax` on
`[0, ∞)` tends to the origin. -/
lemma tendsto_zero_of_isODESolutionOn_of_bound (A : Matrix (Fin n) (Fin n) ℝ) (M μ : ℝ)
    (hμ : 0 < μ)
    (hM : ∀ x₀ : Fin n → ℝ, ∀ t, 0 ≤ t → Real.sqrt ((NormedSpace.exp ((t : ℝ) • A) *ᵥ x₀) ⬝ᵥ
        (NormedSpace.exp ((t : ℝ) • A) *ᵥ x₀)) ≤
      M * Real.exp (-μ * t) * Real.sqrt (x₀ ⬝ᵥ x₀))
    {x : ℝ → Fin n → ℝ} (hx : IsODESolutionOn (fun y => A *ᵥ y) Set.univ (Set.Ici 0) x) :
    Tendsto x atTop (𝓝 0) := by
  have hlim : Tendsto (fun t => M * Real.exp (-μ * t) * Real.sqrt (x 0 ⬝ᵥ x 0)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => Real.exp (-μ * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
    simpa using (h1.const_mul M).mul_const (Real.sqrt (x 0 ⬝ᵥ x 0))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun t => norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  refine (norm_le_sqrt_dotProduct_self _).trans ?_
  rw [eq_expm_mulVec_of_isODESolutionOn hx t ht]
  exact hM (x 0) t ht

/-- Helper: the induced norm bounds the gain, `‖Mv‖₂ ≤ ‖M‖₂‖v‖₂`. -/
lemma sqrt_mulVec_le_matNorm2 (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    Real.sqrt ((M *ᵥ v) ⬝ᵥ (M *ᵥ v)) ≤ matNorm2 M * Real.sqrt (v ⬝ᵥ v) := by
  by_cases hv : v = 0
  · subst hv; simp
  have hs := sqrt_dotProduct_self_pos hv
  set c := ∑ i, ∑ j, |M i j|
  have hc : ∀ i j, |M i j| ≤ c := fun i j =>
    (Finset.single_le_sum (f := fun j => |M i j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, |M i j|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  have hb : BddAbove (Set.range fun x : {x : Fin n → ℝ // x ≠ 0} =>
      Real.sqrt ((M *ᵥ x.1) ⬝ᵥ (M *ᵥ x.1)) / Real.sqrt (x.1 ⬝ᵥ x.1)) := by
    refine ⟨Real.sqrt n * (n * c), ?_⟩
    rintro _ ⟨x, rfl⟩
    rw [div_le_iff₀ (sqrt_dotProduct_self_pos x.2)]
    exact sqrt_mulVec_le_of_abs_le M c hc x.1
  have h := le_ciSup hb ⟨v, hv⟩
  rw [div_le_iff₀ hs] at h
  exact h

/-- Helper (no book label, l10:pro:exponential): `‖M‖₂ ≥ 0`. -/
lemma matNorm2_nonneg (M : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ matNorm2 M :=
  Real.iSup_nonneg fun _ => div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Helper (no book label, l10:pro:exponential): `‖M‖₂ ≤ c` when `‖Mv‖₂ ≤ c‖v‖₂` for all `v`
and `c ≥ 0`. -/
lemma matNorm2_le_of_bound (M : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ v : Fin n → ℝ, Real.sqrt ((M *ᵥ v) ⬝ᵥ (M *ᵥ v)) ≤ c * Real.sqrt (v ⬝ᵥ v)) :
    matNorm2 M ≤ c :=
  Real.iSup_le (fun x => by
    rw [div_le_iff₀ (sqrt_dotProduct_self_pos x.2)]; exact h x.1) hc

/-- Helper (no book label, l10:pro:exponential): `‖M‖₂ ≤ (∑ᵢⱼ mᵢⱼ²)^{1/2}`. -/
lemma matNorm2_le_frob (M : Matrix (Fin n) (Fin n) ℝ) :
    matNorm2 M ≤ Real.sqrt (∑ i, ∑ j, M i j ^ 2) :=
  matNorm2_le_of_bound M _ (Real.sqrt_nonneg _) fun v => by
    rw [← Real.sqrt_mul' _ (dotProduct_self_nonneg_real v)]
    exact Real.sqrt_le_sqrt (mulVec_dotProduct_self_le M v)

/-- Helper (no book label, l10:pro:exponential): `‖MN‖₂ ≤ ‖M‖₂‖N‖₂`. -/
lemma matNorm2_mul_le (M N : Matrix (Fin n) (Fin n) ℝ) :
    matNorm2 (M * N) ≤ matNorm2 M * matNorm2 N :=
  matNorm2_le_of_bound _ _ (mul_nonneg (matNorm2_nonneg M) (matNorm2_nonneg N)) fun v => by
    rw [← mulVec_mulVec, mul_assoc]
    exact (sqrt_mulVec_le_matNorm2 M _).trans
      (mul_le_mul_of_nonneg_left (sqrt_mulVec_le_matNorm2 N v) (matNorm2_nonneg M))

/-- Helper (no book label, l10:pro:exponential): `‖I‖₂ ≤ 1`. -/
lemma matNorm2_one_le : matNorm2 (1 : Matrix (Fin n) (Fin n) ℝ) ≤ 1 :=
  matNorm2_le_of_bound _ _ zero_le_one fun v => by simp

/-- Helper (no book label, l10:pro:exponential): `‖M^k‖₂ ≤ ‖M‖₂^k`. -/
lemma matNorm2_pow_le (M : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    matNorm2 (M ^ k) ≤ matNorm2 M ^ k := by
  induction k with
  | zero => simpa using matNorm2_one_le
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (matNorm2_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right ih (matNorm2_nonneg M))

/-- Helper (no book label, l10:pro:exponential): `|mᵢⱼ| ≤ ‖M‖₂`. -/
lemma abs_apply_le_matNorm2 (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    |M i j| ≤ matNorm2 M := by
  have h := sqrt_mulVec_le_matNorm2 M (Pi.single j 1)
  have h1 : Real.sqrt ((Pi.single j (1 : ℝ) : Fin n → ℝ) ⬝ᵥ Pi.single j 1) = 1 := by simp
  rw [h1, mul_one] at h
  refine le_trans ?_ h
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  have : (M *ᵥ Pi.single j 1) i = M i j := by simp
  rw [← this, sq, dotProduct]
  exact Finset.single_le_sum (f := fun k => (M *ᵥ Pi.single j 1) k * (M *ᵥ Pi.single j 1) k)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)

/-- Helper (no book label, l10:pro:exponential): `e^{A(kT)} = (e^{AT})^k`. -/
lemma expm_nat_mul (A : Matrix (Fin n) (Fin n) ℝ) (T : ℝ) (k : ℕ) :
    NormedSpace.exp (((k * T) : ℝ) • A) = NormedSpace.exp ((T : ℝ) • A) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, expm_add, ih, pow_succ]

/-- Helper (no book label, l10:pro:exponential): `‖e^{As}‖₂` is bounded on `[0, T]`. -/
lemma matNorm2_expm_bddOn (A : Matrix (Fin n) (Fin n) ℝ) (T : ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ s ∈ Set.Icc 0 T, matNorm2 (NormedSpace.exp ((s : ℝ) • A)) ≤ B := by
  have hc : Continuous fun s => Real.sqrt (∑ i, ∑ j, NormedSpace.exp ((s : ℝ) • A) i j ^ 2) := by
    have := continuous_expm A
    fun_prop
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).bddAbove_image hc.continuousOn
  refine ⟨max B 1, le_max_right _ _, fun s hs => (matNorm2_le_frob _).trans
    ((hB ⟨s, hs, rfl⟩).trans (le_max_left _ _))⟩

/-- Helper (no book label, l10:pro:exponential): if `‖e^{At}‖₂ → 0` then
`‖e^{At}‖₂ ≤ Me^{-μt}` for some `M ≥ 1`, `μ > 0`. -/
lemma matNorm2_expm_exp_bound_of_tendsto (A : Matrix (Fin n) (Fin n) ℝ)
    (h : Tendsto (fun t => matNorm2 (NormedSpace.exp ((t : ℝ) • A))) atTop (𝓝 0)) :
    ∃ M μ : ℝ, 1 ≤ M ∧ 0 < μ ∧ ∀ t, 0 ≤ t → matNorm2 (NormedSpace.exp ((t : ℝ) • A)) ≤ M * Real.exp
        (-μ * t) := by
  obtain ⟨T, hT⟩ := (eventually_ge_atTop 1).and (h.eventually (eventually_le_nhds
    (by norm_num : (0 : ℝ) < 1 / 2))) |>.exists
  have hT0 : 0 < T := by linarith [hT.1]
  obtain ⟨B, hB1, hB⟩ := matNorm2_expm_bddOn A T
  refine ⟨2 * B, Real.log 2 / T, by linarith, div_pos (Real.log_pos one_lt_two) hT0,
    fun t ht => ?_⟩
  set k := ⌊t / T⌋₊
  have hk1 : (k : ℝ) * T ≤ t := by
    have := Nat.floor_le (div_nonneg ht hT0.le)
    rwa [le_div_iff₀ hT0] at this
  have hk2 : t < (k + 1) * T := by
    have := Nat.lt_floor_add_one (t / T)
    rwa [div_lt_iff₀ hT0] at this
  have hsplit : NormedSpace.exp ((t : ℝ) • A) = NormedSpace.exp (((t - k * T) : ℝ) • A) *
      NormedSpace.exp ((T : ℝ) • A) ^ k := by
    rw [← expm_nat_mul, ← expm_add]; ring_nf
  have h1 : matNorm2 (NormedSpace.exp ((t : ℝ) • A)) ≤ B * (1 / 2) ^ k := by
    rw [hsplit]
    refine (matNorm2_mul_le _ _).trans (mul_le_mul (hB _ ⟨by linarith, by linarith⟩)
      ((matNorm2_pow_le _ k).trans (pow_le_pow_left₀ (matNorm2_nonneg _) hT.2 k))
      (matNorm2_nonneg _) (by linarith))
  refine h1.trans ?_
  have h2 : ((1 : ℝ) / 2) ^ k = 2 * Real.exp (-(Real.log 2) * (k + 1)) := by
    rw [neg_mul, Real.exp_neg, mul_comm, Real.exp_mul, Real.exp_log two_pos]
    rw [Real.rpow_add two_pos, Real.rpow_one, Real.rpow_natCast]
    field_simp
    rw [← mul_pow]; norm_num
  rw [h2]
  have h3 : Real.exp (-(Real.log 2) * (k + 1)) ≤ Real.exp (-(Real.log 2 / T) * t) := by
    refine Real.exp_le_exp.2 ?_
    have hl := Real.log_pos one_lt_two
    rw [neg_mul, neg_mul, neg_le_neg_iff, div_mul_eq_mul_div, div_le_iff₀ hT0]
    nlinarith
  nlinarith [Real.exp_pos (-(Real.log 2) * (k + 1))]

/-- Helper (no book label, l10:pro:exponential): `|yᵢ| ≤ ‖y‖₂`. -/
lemma abs_le_sqrt_dotProduct_self (y : Fin n → ℝ) (i : Fin n) : |y i| ≤ Real.sqrt (y ⬝ᵥ y) := by
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  rw [sq, dotProduct]
  exact Finset.single_le_sum (f := fun k => y k * y k) (fun _ _ => mul_self_nonneg _)
    (Finset.mem_univ i)

/-- Helper (no book label, l10:pro:exponential): a bound `‖e^{At}‖₂ ≤ g(t)` gives
`‖e^{At}x₀‖₂ ≤ g(t)‖x₀‖₂`. -/
lemma sqrt_mulVec_expm_le (A : Matrix (Fin n) (Fin n) ℝ) (g : ℝ → ℝ)
    (hg : ∀ t, 0 ≤ t → matNorm2 (NormedSpace.exp ((t : ℝ) • A)) ≤ g t) (x₀ : Fin n → ℝ) (t : ℝ) (ht
        : 0 ≤ t) :
    Real.sqrt ((NormedSpace.exp ((t : ℝ) • A) *ᵥ x₀) ⬝ᵥ (NormedSpace.exp ((t : ℝ) • A) *ᵥ x₀)) ≤ g
        t * Real.sqrt (x₀ ⬝ᵥ x₀) :=
  (sqrt_mulVec_le_matNorm2 _ _).trans (mul_le_mul_of_nonneg_right (hg t ht) (Real.sqrt_nonneg _))

/-- Helper (no book label, l10:pro:exponential): asymptotic stability of
`ẋ = Ax` gives `‖e^{At}‖₂ → 0`. -/
lemma tendsto_matNorm2_expm_of_isAsymptoticallyStable (A : Matrix (Fin n) (Fin n) ℝ)
    (h : IsAsymptoticallyStable (fun y => A *ᵥ y) Set.univ) :
    Tendsto (fun t => matNorm2 (NormedSpace.exp ((t : ℝ) • A))) atTop (𝓝 0) := by
  obtain ⟨_, δ, hδ, h⟩ := h
  set c := δ / 2
  have hc : 0 < c := by positivity
  have hcol : ∀ j : Fin n, Tendsto (fun t => Real.sqrt ((NormedSpace.exp ((t : ℝ) • A) *ᵥ Pi.single
      j 1) ⬝ᵥ
      (NormedSpace.exp ((t : ℝ) • A) *ᵥ Pi.single j 1))) atTop (𝓝 0) := fun j => by
    have hx₀ : Real.sqrt ((c • (Pi.single j 1 : Fin n → ℝ)) ⬝ᵥ (c • Pi.single j 1)) < δ := by
      rw [sqrt_dotProduct_smul, abs_of_pos hc]; simp [c]; linarith
    have hb := (h _ hx₀).2 _ (isODESolutionOn_expm_mulVec A (c • Pi.single j 1))
      (by simp)
    simp only [mulVec_smul, sqrt_dotProduct_smul, abs_of_pos hc] at hb
    have := hb.const_mul c⁻¹
    simp only [mul_zero, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at this
    exact this
  have hent : ∀ i j : Fin n, Tendsto (fun t => NormedSpace.exp ((t : ℝ) • A) i j) atTop (𝓝 0) :=
      fun i j => by
    refine squeeze_zero_norm (fun t => ?_) (hcol j)
    have : (NormedSpace.exp ((t : ℝ) • A) *ᵥ Pi.single j 1) i = NormedSpace.exp ((t : ℝ) • A) i j
        := by simp
    rw [Real.norm_eq_abs, ← this]
    exact abs_le_sqrt_dotProduct_self _ i
  have hfrob : Tendsto (fun t => Real.sqrt (∑ i, ∑ j, NormedSpace.exp ((t : ℝ) • A) i j ^ 2)) atTop
      (𝓝 0) := by
    have : Tendsto (fun t => Real.sqrt (∑ i, ∑ j, NormedSpace.exp ((t : ℝ) • A) i j ^ 2)) atTop
        (𝓝 (Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (0 : ℝ) ^ 2))) :=
      (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
        (hent i j).pow 2).sqrt
    simpa using this
  exact squeeze_zero (fun t => matNorm2_nonneg _) (fun t => matNorm2_le_frob _) hfrob

/-- `l10:pro:exponential` (part: (i)) The origin of `ẋ = Ax` is stable iff `‖e^{At}‖₂ ≤ M` for
some constant `M` and all `t ≥ 0`; in that case `‖x(t)‖₂ ≤ M‖x₀‖₂` for every `x₀`.
DECISION: "`x(t)`" is any solution on `[0, ∞)`; "in that case" is: for every such `M`. -/
private theorem isLyapunovStable_linear_iff_expm_bounded (A : Matrix (Fin n) (Fin n) ℝ) :
    let f : (Fin n → ℝ) → Fin n → ℝ := fun y => A *ᵥ y
    (IsLyapunovStable f Set.univ ↔ ∃ M : ℝ, ∀ t, 0 ≤ t → matNorm2 (NormedSpace.exp ((t : ℝ) • A)) ≤
        M) ∧
    ∀ M : ℝ, (∀ t, 0 ≤ t → matNorm2 (NormedSpace.exp ((t : ℝ) • A)) ≤ M) →
      ∀ x : ℝ → Fin n → ℝ, IsODESolutionOn f Set.univ (Set.Ici 0) x → ∀ t, 0 ≤ t →
        Real.sqrt (x t ⬝ᵥ x t) ≤ M * Real.sqrt (x 0 ⬝ᵥ x 0) := by
  intro f
  refine ⟨⟨fun hs => ?_, fun ⟨M, hM⟩ => isLyapunovStable_linear_of_bound A M fun x₀ t ht =>
    sqrt_mulVec_expm_le A (fun _ => M) hM x₀ t ht⟩, fun M hM x hx t ht => ?_⟩
  · obtain ⟨δ, hδ, h⟩ := hs 1 one_pos
    refine ⟨2 / δ, fun t ht => matNorm2_le_of_bound _ _ (by positivity) fun v => ?_⟩
    by_cases hv : v = 0
    · subst hv; simp
    have hr := sqrt_dotProduct_self_pos hv
    set r := Real.sqrt (v ⬝ᵥ v)
    set c := δ / (2 * r)
    have hc : 0 < c := by positivity
    have hcr : c * (2 * r) = δ := by simp only [c]; field_simp
    have hx₀ : Real.sqrt ((c • v) ⬝ᵥ (c • v)) < δ := by
      rw [sqrt_dotProduct_smul, abs_of_pos hc]; nlinarith
    have hb := (h _ hx₀).2 _ (isODESolutionOn_expm_mulVec A (c • v)) (by simp) t ht
    simp only [mulVec_smul] at hb
    rw [sqrt_dotProduct_smul, abs_of_pos hc] at hb
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
    nlinarith [Real.sqrt_nonneg ((NormedSpace.exp ((t : ℝ) • A) *ᵥ v) ⬝ᵥ (NormedSpace.exp ((t : ℝ)
        • A) *ᵥ v))]
  · rw [eq_expm_mulVec_of_isODESolutionOn hx t ht]
    exact sqrt_mulVec_expm_le A (fun _ => M) hM _ t ht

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

/-- `l10:thm:eigen` The origin of `ẋ = Ax` is asymptotically stable iff every eigenvalue `λ` of `A`
has `Re λ < 0`. In that case, for every `μ` with `0 < μ < -maxᵢ Re λᵢ` there is `M` with
`‖x(t)‖₂ ≤ Me^{-μt}‖x₀‖₂` for all `t ≥ 0` and all `x₀`.
DECISION: `maxᵢ Re λᵢ` as in `l10:lem:growth`; `x(t)` any solution on `[0, ∞)`. -/
private theorem isAsymptoticallyStable_linear_iff_re_neg (A : Matrix (Fin n) (Fin n) ℝ) :
    let f : (Fin n → ℝ) → Fin n → ℝ := fun y => A *ᵥ y
    (IsAsymptoticallyStable f Set.univ ↔ ∀ lam ∈ spectrum ℂ (complexify A), lam.re < 0) ∧
    ((∀ lam ∈ spectrum ℂ (complexify A), lam.re < 0) →
      ∀ α : ℝ, IsGreatest ((fun lam : ℂ => lam.re) '' spectrum ℂ (complexify A)) α →
        ∀ μ : ℝ, 0 < μ → μ < -α → ∃ M : ℝ, ∀ x : ℝ → Fin n → ℝ,
          IsODESolutionOn f Set.univ (Set.Ici 0) x → ∀ t, 0 ≤ t →
            Real.sqrt (x t ⬝ᵥ x t) ≤ M * Real.exp (-μ * t) * Real.sqrt (x 0 ⬝ᵥ x 0)) := by
  intro f
  refine ⟨⟨fun h => (isHurwitz_iff_forall_mem_spectrum A).1 (isHurwitz_of_isAsymptoticallyStable A
      h),
    fun h => isAsymptoticallyStable_linear_of_isHurwitz A ((isHurwitz_iff_forall_mem_spectrum A).2
        h)⟩,
    fun _ α hα μ _ hμα => ?_⟩
  obtain ⟨M, hM⟩ := (matNorm2_expm_le_poly_mul_exp A α hα).2 (-μ) (by linarith)
  refine ⟨M, fun x hx t ht => ?_⟩
  rw [eq_expm_mulVec_of_isODESolutionOn hx t ht]
  exact sqrt_mulVec_expm_le A (fun t => M * Real.exp (-μ * t)) hM (x 0) t ht

/-- Helper (no book label, l10:thm:marginal): `|(e^{At})ᵢⱼ| = |(e^{t A}eⱼ)ᵢ|` over `ℂ`. -/
lemma abs_expm_apply_eq_norm (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (i j : Fin n) :
    |NormedSpace.exp ((t : ℝ) • A) i j| = ‖(NormedSpace.exp ((t : ℂ) • complexify A) *ᵥ Pi.single j
        1) i‖ := by
  rw [← complexify_expm]
  simp [complexify, mulVec, dotProduct, Pi.single_apply]

/-- Helper (no book label, l10:thm:marginal): a bound `‖e^{At}‖₂ ≤ B` bounds every component of
`e^{tA}w` over `ℂ` by `B ∑ⱼ |wⱼ|`. -/
lemma norm_exp_mulVec_apply_le (A : Matrix (Fin n) (Fin n) ℝ) (B : ℝ)
    (hB : ∀ t, 0 ≤ t → matNorm2 (NormedSpace.exp ((t : ℝ) • A)) ≤ B) (w : Fin n → ℂ) (i : Fin n) (t
        : ℝ)
    (ht : 0 ≤ t) :
    ‖(NormedSpace.exp ((t : ℂ) • complexify A) *ᵥ w) i‖ ≤ B * ∑ j, ‖w j‖ := by
  rw [← complexify_expm]
  simp only [mulVec, dotProduct, complexify, map_apply]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [norm_mul, Complex.coe_algebraMap, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((abs_apply_le_matNorm2 _ i j).trans (hB t ht))
    (norm_nonneg _)

/-- `l10:thm:marginal` For `A ∈ ℝⁿˣⁿ` the origin of `ẋ = Ax` is (i) asymptotically stable iff
`Re λ < 0` for every eigenvalue; (ii) stable iff `Re λ ≤ 0` for every eigenvalue and every
eigenvalue with `Re λ = 0` is semisimple; (iii) unstable iff some eigenvalue has `Re λ > 0` or
some eigenvalue with `Re λ = 0` is not semisimple. -/
private theorem linear_stability_classification (A : Matrix (Fin n) (Fin n) ℝ) :
    let f : (Fin n → ℝ) → Fin n → ℝ := fun y => A *ᵥ y
    (IsAsymptoticallyStable f Set.univ ↔ ∀ lam ∈ spectrum ℂ (complexify A), lam.re < 0) ∧
    (IsLyapunovStable f Set.univ ↔ (∀ lam ∈ spectrum ℂ (complexify A), lam.re ≤ 0) ∧
      ∀ lam ∈ spectrum ℂ (complexify A), lam.re = 0 → IsSemisimpleEigenvalue (complexify A) lam) ∧
    (¬ IsLyapunovStable f Set.univ ↔ (∃ lam ∈ spectrum ℂ (complexify A), 0 < lam.re) ∨
      ∃ lam ∈ spectrum ℂ (complexify A), lam.re = 0 ∧ ¬ IsSemisimpleEigenvalue (complexify A) lam)
          := by
  intro f
  have hii : IsLyapunovStable f Set.univ ↔ (∀ lam ∈ spectrum ℂ (complexify A), lam.re ≤ 0) ∧
      ∀ lam ∈ spectrum ℂ (complexify A), lam.re = 0 → IsSemisimpleEigenvalue (complexify A) lam :=
          by
    rw [(isLyapunovStable_linear_iff_expm_bounded A).1]
    constructor
    · rintro ⟨B, hB⟩
      have hbd := norm_exp_mulVec_apply_le A B hB
      refine ⟨fun lam hlam => ?_, fun lam hlam hre => ?_⟩
      · by_contra hpos
        replace hpos := not_le.1 hpos
        obtain ⟨w, hw0, hw⟩ :=
          (exists_mulVec_eq_smul_iff_det (complexify A) lam).2 ((mem_spectrum_iff_det (complexify
              A) lam).1 hlam)
        obtain ⟨i, hi⟩ := Function.ne_iff.1 hw0
        have htend : Tendsto (fun t : ℝ => Real.exp (t * lam.re) * ‖w i‖) atTop atTop :=
          (Real.tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const hpos)).atTop_mul_const
            (norm_pos_iff.2 hi)
        obtain ⟨t, ht⟩ := ((htend.eventually_gt_atTop (B * ∑ j, ‖w j‖)).and
          (eventually_ge_atTop 0)).exists
        have := hbd w i t ht.2
        rw [exp_smul_mulVec_of_eigen _ lam w hw t, Pi.smul_apply, smul_eq_mul, norm_mul,
          Complex.norm_exp] at this
        have hre : ((t : ℂ) * lam).re = t * lam.re := by simp
        rw [hre] at this
        linarith [ht.1]
      · by_contra hss
        obtain ⟨w, hw2, hw1⟩ := exists_defective_vec (complexify A) lam hss
        obtain ⟨i, hi⟩ := Function.ne_iff.1 hw1
        set u := (complexify A - lam • 1) *ᵥ w
        have hexp : ∀ t : ℝ, NormedSpace.exp ((t : ℂ) • complexify A) *ᵥ w =
            Complex.exp (t * lam) • (w + (t : ℂ) • u) := by
          intro t
          rw [exp_smul_mulVec_of_pow_mulVec_eq_zero _ lam 2 w hw2 t]
          simp [Finset.sum_range_succ, u]
        have hlow : ∀ t : ℝ, 0 ≤ t → t * ‖u i‖ - ‖w i‖ ≤ B * ∑ j, ‖w j‖ := by
          intro t ht
          have := hbd w i t ht
          rw [hexp, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_exp] at this
          have hre' : ((t : ℂ) * lam).re = 0 := by simp [hre]
          rw [hre', Real.exp_zero, one_mul] at this
          have h2 : ‖(t : ℂ) • u i‖ ≤ ‖(w + (t : ℂ) • u) i‖ + ‖w i‖ := by
            calc ‖(t : ℂ) • u i‖ = ‖(w + (t : ℂ) • u) i - w i‖ := by simp
              _ ≤ _ := norm_sub_le _ _
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht] at h2
          linarith
        have hu : 0 < ‖u i‖ := norm_pos_iff.2 hi
        set c := |B * ∑ j, ‖w j‖| + ‖w i‖ + 1
        have hc : 0 ≤ c / ‖u i‖ := by positivity
        have := hlow _ hc
        rw [div_mul_cancel₀ _ hu.ne'] at this
        linarith [le_abs_self (B * ∑ j, ‖w j‖)]
    · rintro ⟨hle, hss⟩
      have hbv : ∀ v : Fin n → ℂ, ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
          ‖NormedSpace.exp ((t : ℂ) • complexify A) *ᵥ v‖ ≤ C := by
        intro v
        have htop := Module.End.iSup_maxGenEigenspace_eq_top (complexify A).mulVecLin
        have hv : v ∈ ⨆ μ, Module.End.maxGenEigenspace (complexify A).mulVecLin μ := by
          rw [htop]; trivial
        refine Submodule.iSup_induction _ (motive := fun v => ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
          ‖NormedSpace.exp ((t : ℂ) • complexify A) *ᵥ v‖ ≤ C) hv ?_ ⟨0, fun t _ => by simp⟩ ?_
        · intro μ w hw
          by_cases hw0 : w = 0
          · exact ⟨0, fun t _ => by simp [hw0]⟩
          have hw' := hw
          rw [Module.End.mem_maxGenEigenspace] at hw'
          obtain ⟨k, hk⟩ := hw'
          rw [pow_sub_smul_apply] at hk
          have hspec : μ ∈ spectrum ℂ (complexify A) := by
            by_contra hμ
            rw [spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one] at hμ
            have hu : IsUnit ((complexify A - μ • 1) ^ k) := by
              have : complexify A - μ • 1 = -(μ • 1 - complexify A) := by abel
              rw [this]; exact hμ.neg.pow k
            obtain ⟨u, hu⟩ := hu
            apply hw0
            calc w = (↑u⁻¹ * ↑u : Matrix (Fin n) (Fin n) ℂ) *ᵥ w := by
                  rw [Units.inv_mul, one_mulVec]
              _ = 0 := by rw [← mulVec_mulVec, hu, hk, mulVec_zero]
          rcases (hle μ hspec).lt_or_eq with hneg | hzero
          · obtain ⟨C, β, hβ, hC⟩ := expDecay_genEigen _ μ hneg k w hk
            refine ⟨|C|, fun t ht => (hC t ht).trans ?_⟩
            calc C * Real.exp (-β * t) ≤ |C| * Real.exp (-β * t) :=
                  mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
              _ ≤ |C| * 1 := mul_le_mul_of_nonneg_left
                  (Real.exp_le_one_iff.2 (by nlinarith)) (abs_nonneg C)
              _ = |C| := mul_one _
          · have he : w ∈ Module.End.eigenspace (complexify A).mulVecLin μ := by
              rw [← (isSemisimpleEigenvalue_iff_maxGenEigenspace _ μ).1 (hss μ hspec hzero)]
              exact hw
            rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply] at he
            refine ⟨‖w‖, fun t _ => ?_⟩
            rw [exp_smul_mulVec_of_eigen _ μ w he t, norm_smul, Complex.norm_exp]
            have : ((t : ℂ) * μ).re = 0 := by simp [hzero]
            rw [this, Real.exp_zero, one_mul]
        · rintro x y ⟨C₁, h₁⟩ ⟨C₂, h₂⟩
          exact ⟨C₁ + C₂, fun t ht => by
            rw [mulVec_add]; exact (norm_add_le _ _).trans (add_le_add (h₁ t ht) (h₂ t ht))⟩
      choose C hC using fun j : Fin n => hbv (Pi.single j 1)
      refine ⟨n * ∑ j, |C j|, fun t ht => matNorm2_le_of_abs_apply_le _ _
        (Finset.sum_nonneg fun j _ => abs_nonneg _) fun i j => ?_⟩
      rw [abs_expm_apply_eq_norm]
      exact (norm_le_pi_norm _ i).trans ((hC j t ht).trans ((le_abs_self _).trans
        (Finset.single_le_sum (f := fun j => |C j|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ j))))
  refine ⟨(isAsymptoticallyStable_linear_iff_re_neg A).1, hii, ?_⟩
  rw [hii]
  simp only [not_and_or, not_forall, not_le, exists_prop]

/-- Helper (no book label, l10:thm:dtmain): the iterates of `x ↦ Ax` are `fᵗ(x) = Aᵗx`. -/
lemma iterate_mulVec_eq_pow_mulVec (A : Matrix (Fin n) (Fin n) ℝ) (t : ℕ) (x : Fin n → ℝ) :
    (fun y => A *ᵥ y)^[t] x = (A ^ t) *ᵥ x := by
  induction t with
  | zero => simp
  | succ t ih => rw [Function.iterate_succ_apply', ih, pow_succ', mulVec_mulVec]

/-- Helper (no book label, l10:thm:dtmain): the origin of `x(t+1) = Ax(t)` is stable iff the
entries of the powers `Aᵗ` are bounded. -/
lemma isLyapunovStableDT_linear_iff_pow_bounded (A : Matrix (Fin n) (Fin n) ℝ) :
    IsLyapunovStableDT (fun y => A *ᵥ y) Set.univ ↔
      ∃ B : ℝ, ∀ t : ℕ, ∀ i j, |(A ^ t) i j| ≤ B := by
  constructor
  · intro h
    obtain ⟨δ, hδ, hb⟩ := h 1 one_pos
    refine ⟨2 / δ, fun t i j => ?_⟩
    set c := δ / 2
    have hc : 0 < c := by positivity
    have hx₀ : Real.sqrt ((c • Pi.single j 1 : Fin n → ℝ) ⬝ᵥ (c • Pi.single j 1)) < δ := by
      have : (c • Pi.single j 1 : Fin n → ℝ) ⬝ᵥ (c • Pi.single j 1) = c * c := by simp
      rw [this, Real.sqrt_mul_self hc.le]; simp only [c]; linarith
    have h1 := (hb _ hx₀ t).2
    rw [iterate_mulVec_eq_pow_mulVec] at h1
    have h2 := abs_le_sqrt_dotProduct_self ((A ^ t) *ᵥ (c • Pi.single j 1)) i
    have he : ((A ^ t) *ᵥ (c • Pi.single j 1)) i = c * (A ^ t) i j := by simp [mulVec_smul]
    rw [he, abs_mul, abs_of_pos hc] at h2
    rw [le_div_iff₀ hδ]
    simp only [c] at h2
    nlinarith [abs_nonneg ((A ^ t) i j)]
  · rintro ⟨B, hB⟩ ε hε
    set K := (n : ℝ) * |B| + 1
    have hK : 0 < K := by positivity
    refine ⟨ε / K, by positivity, fun x₀ hx₀ t => ⟨Set.mem_univ _, ?_⟩⟩
    rw [iterate_mulVec_eq_pow_mulVec]
    have hm := matNorm2_le_of_abs_apply_le (A ^ t) |B| (abs_nonneg B) fun i j =>
      (hB t i j).trans (le_abs_self B)
    have hs := Real.sqrt_nonneg (x₀ ⬝ᵥ x₀)
    calc Real.sqrt ((A ^ t *ᵥ x₀) ⬝ᵥ (A ^ t *ᵥ x₀))
        ≤ matNorm2 (A ^ t) * Real.sqrt (x₀ ⬝ᵥ x₀) := sqrt_mulVec_le_matNorm2 _ _
      _ ≤ K * Real.sqrt (x₀ ⬝ᵥ x₀) := mul_le_mul_of_nonneg_right (by linarith) hs
      _ < K * (ε / K) := mul_lt_mul_of_pos_left hx₀ hK
      _ = ε := by field_simp

/-- Helper (no book label, l10:thm:dtmain): an entrywise bound `|(Aᵗ)ᵢⱼ| ≤ B` bounds every
component of `Aᵗw` over `ℂ` by `B ∑ⱼ |wⱼ|`. -/
lemma norm_complexify_pow_mulVec_apply_le (A : Matrix (Fin n) (Fin n) ℝ) (t : ℕ) (B : ℝ)
    (hB : ∀ i j, |(A ^ t) i j| ≤ B) (w : Fin n → ℂ) (i : Fin n) :
    ‖((complexify A) ^ t *ᵥ w) i‖ ≤ B * ∑ j, ‖w j‖ := by
  rw [← complexify_pow]
  simp only [mulVec, dotProduct, complexify, map_apply]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [norm_mul, Complex.coe_algebraMap, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hB i j) (norm_nonneg _)

/-- Helper (no book label, l10:thm:dtmain): along an eigenvector, `Mᵗw = μᵗw`. -/
lemma pow_mulVec_of_mulVec_eq_smul (M : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) (w : Fin n → ℂ)
    (hw : M *ᵥ w = μ • w) (t : ℕ) : M ^ t *ᵥ w = μ ^ t • w := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, hw, smul_smul, pow_succ]

/-- Helper (no book label, l10:thm:dtmain): along `w` with `(M - μI)²w = 0`,
`M^{t+1}w = μ^{t+1}w + (t+1)μᵗ(M - μI)w`. -/
lemma pow_succ_mulVec_of_sq_mulVec_eq_zero (M : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ)
    (w : Fin n → ℂ) (hw2 : (M - μ • 1) ^ 2 *ᵥ w = 0) (t : ℕ) :
    M ^ (t + 1) *ᵥ w = μ ^ (t + 1) • w + (((t + 1 : ℕ) : ℂ) * μ ^ t) • ((M - μ • 1) *ᵥ w) := by
  set u := (M - μ • 1) *ᵥ w with hu
  have hMw : M *ᵥ w = μ • w + u := by
    rw [hu, sub_mulVec, smul_mulVec, one_mulVec]; abel
  have hMu : M *ᵥ u = μ • u := by
    have h0 : (M - μ • 1) *ᵥ u = 0 := by rw [hu, mulVec_mulVec, ← pow_two, hw2]
    rwa [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at h0
  induction t with
  | zero => simp [hMw]
  | succ t ih =>
    rw [pow_succ', ← mulVec_mulVec, ih, mulVec_add, mulVec_smul, mulVec_smul, hMw, hMu]
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring

/-- Helper (no book label, l10:thm:dtmain): a nonzero generalized eigenvector,
`(M - μI)ᵏw = 0`, `w ≠ 0`, has `μ ∈ σ(M)`. -/
lemma mem_spectrum_of_pow_sub_smul_mulVec_eq_zero (M : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) (k : ℕ)
    (w : Fin n → ℂ) (hw0 : w ≠ 0) (hk : (M - μ • 1) ^ k *ᵥ w = 0) : μ ∈ spectrum ℂ M := by
  by_contra hμ
  rw [spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one] at hμ
  have hu : IsUnit ((M - μ • 1) ^ k) := by
    have : M - μ • 1 = -(μ • 1 - M) := by abel
    rw [this]; exact hμ.neg.pow k
  obtain ⟨u, hu⟩ := hu
  apply hw0
  calc w = (↑u⁻¹ * ↑u : Matrix (Fin n) (Fin n) ℂ) *ᵥ w := by
        rw [Units.inv_mul, one_mulVec]
    _ = 0 := by rw [← mulVec_mulVec, hu, hk, mulVec_zero]

/-- Helper (no book label, l10:thm:dtmain): a property of vectors that holds at `0`, is closed
under addition and holds on every generalized eigenvector `(M - μI)ᵏw = 0`, `μ ∈ σ(M)`, holds
for every vector. -/
lemma forall_of_genEigenvector (M : Matrix (Fin n) (Fin n) ℂ) (p : (Fin n → ℂ) → Prop)
    (h0 : p 0) (hadd : ∀ x y, p x → p y → p (x + y))
    (hgen : ∀ μ ∈ spectrum ℂ M, ∀ (k : ℕ) (w : Fin n → ℂ), (M - μ • 1) ^ k *ᵥ w = 0 → p w)
    (v : Fin n → ℂ) : p v := by
  have htop := Module.End.iSup_maxGenEigenspace_eq_top M.mulVecLin
  have hv : v ∈ ⨆ μ, Module.End.maxGenEigenspace M.mulVecLin μ := by
    rw [htop]; trivial
  refine Submodule.iSup_induction _ (motive := p) hv ?_ h0 hadd
  intro μ w hw
  by_cases hw0 : w = 0
  · rw [hw0]; exact h0
  rw [Module.End.mem_maxGenEigenspace] at hw
  obtain ⟨k, hk⟩ := hw
  rw [pow_sub_smul_apply] at hk
  exact hgen μ (mem_spectrum_of_pow_sub_smul_mulVec_eq_zero M μ k w hw0 hk) k w hk

/-- Helper (no book label, l10:thm:dtmain): along a generalized eigenvector with `|μ| < 1`, the
orbit `Mᵗw` is bounded. -/
lemma exists_bound_pow_mulVec_of_genEigen (M : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) (hμ : ‖μ‖ < 1)
    (k : ℕ) (w : Fin n → ℂ) (hk : (M - μ • 1) ^ k *ᵥ w = 0) :
    ∃ C : ℝ, ∀ t : ℕ, ‖M ^ t *ᵥ w‖ ≤ C := by
  induction k generalizing w with
  | zero => exact ⟨0, fun t => by simp_all⟩
  | succ k ih =>
    set u := (M - μ • 1) *ᵥ w with hu
    obtain ⟨B, hB⟩ := ih u (by rw [hu, mulVec_mulVec, ← pow_succ]; exact hk)
    have hMw : M *ᵥ w = μ • w + u := by
      rw [hu, sub_mulVec, smul_mulVec, one_mulVec]; abel
    have h1 : 0 < 1 - ‖μ‖ := by linarith
    refine ⟨max ‖w‖ (B / (1 - ‖μ‖)), fun t => ?_⟩
    induction t with
    | zero => simp
    | succ t iht =>
      have hstep : M ^ (t + 1) *ᵥ w = μ • (M ^ t *ᵥ w) + M ^ t *ᵥ u := by
        rw [pow_succ, ← mulVec_mulVec, hMw, mulVec_add, mulVec_smul]
      rw [hstep]
      have hC0 : 0 ≤ max ‖w‖ (B / (1 - ‖μ‖)) := (norm_nonneg w).trans (le_max_left _ _)
      have hCB : B ≤ (1 - ‖μ‖) * max ‖w‖ (B / (1 - ‖μ‖)) := by
        have := le_max_right ‖w‖ (B / (1 - ‖μ‖))
        rw [div_le_iff₀ h1] at this; linarith
      calc ‖μ • (M ^ t *ᵥ w) + M ^ t *ᵥ u‖ ≤ ‖μ‖ * ‖M ^ t *ᵥ w‖ + B :=
            (norm_add_le _ _).trans (add_le_add (norm_smul_le _ _) (hB t))
        _ ≤ ‖μ‖ * max ‖w‖ (B / (1 - ‖μ‖)) + B :=
            by gcongr
        _ ≤ max ‖w‖ (B / (1 - ‖μ‖)) := by linarith

/-- Helper (no book label, l10:thm:dtmain): if every eigenvalue has `|μ| < 1`, or `|μ| ≤ 1` and is
semisimple, every orbit `Mᵗv` is bounded. -/
lemma exists_bound_pow_mulVec (M : Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ μ ∈ spectrum ℂ M, ‖μ‖ < 1 ∨ (‖μ‖ ≤ 1 ∧ IsSemisimpleEigenvalue M μ))
    (v : Fin n → ℂ) : ∃ C : ℝ, ∀ t : ℕ, ‖M ^ t *ᵥ v‖ ≤ C := by
  refine forall_of_genEigenvector M (fun v => ∃ C : ℝ, ∀ t : ℕ, ‖M ^ t *ᵥ v‖ ≤ C)
    ⟨0, fun t => by simp⟩ ?_ ?_ v
  · rintro x y ⟨C₁, h₁⟩ ⟨C₂, h₂⟩
    exact ⟨C₁ + C₂, fun t => by
      rw [mulVec_add]; exact (norm_add_le _ _).trans (add_le_add (h₁ t) (h₂ t))⟩
  · intro μ hμ k w hk
    rcases h μ hμ with hlt | ⟨hle, hss⟩
    · exact exists_bound_pow_mulVec_of_genEigen M μ hlt k w hk
    · have hw : w ∈ Module.End.maxGenEigenspace M.mulVecLin μ := by
        rw [Module.End.mem_maxGenEigenspace]; exact ⟨k, by rw [pow_sub_smul_apply]; exact hk⟩
      have he : w ∈ Module.End.eigenspace M.mulVecLin μ := by
        rw [← (isSemisimpleEigenvalue_iff_maxGenEigenspace _ μ).1 hss]; exact hw
      rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply] at he
      refine ⟨‖w‖, fun t => ?_⟩
      rw [pow_mulVec_of_mulVec_eq_smul M μ w he t, norm_smul, norm_pow]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hle)

/-- Helper (no book label, l10:thm:dtmain): `|(Aᵗ)ᵢⱼ| = |((complexify A)ᵗeⱼ)ᵢ|`. -/
lemma abs_pow_apply_eq_norm_toℂ (A : Matrix (Fin n) (Fin n) ℝ) (t : ℕ) (i j : Fin n) :
    |(A ^ t) i j| = ‖((complexify A) ^ t *ᵥ Pi.single j 1) i‖ := by
  rw [← complexify_pow]
  simp [complexify, mulVec, dotProduct, Pi.single_apply]

/-- Helper (no book label, l10:thm:dtmain): if every eigenvalue has `|λ| < 1`, then
`‖Aᵗ‖₂ ≤ Mρᵗ` for some `M ≥ 1`, `ρ ∈ (0, 1)`. -/
lemma matNorm2_pow_le_of_spectrum_lt_one (A : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ lam ∈ spectrum ℂ (complexify A), ‖lam‖ < 1) :
    ∃ M ρ : ℝ, 1 ≤ M ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ t : ℕ, matNorm2 (A ^ t) ≤ M * ρ ^ t := by
  obtain ⟨r, hr0, hr1, hr⟩ : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ lam ∈ spectrum ℂ (complexify A), ‖lam‖ ≤ r
      := by
    by_cases hne : (spectrum ℂ (complexify A)).Nonempty
    · obtain ⟨x, hx, hmax⟩ :=
        Set.exists_max_image _ (fun z : ℂ => ‖z‖) (Matrix.finite_spectrum (complexify A)) hne
      exact ⟨‖x‖, norm_nonneg _, h x hx, hmax⟩
    · exact ⟨0, le_rfl, one_pos, fun lam hlam => (hne ⟨lam, hlam⟩).elim⟩
  set ρ : ℝ := (1 + r) / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := by rw [hρ]; linarith
  set s : ℂ := ((ρ⁻¹ : ℝ) : ℂ) with hs
  have hs0 : s ≠ 0 := by rw [hs]; exact_mod_cast (inv_pos.2 hρ0).ne'
  have hsn : ‖s‖ = ρ⁻¹ := by rw [hs, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hspec : ∀ μ ∈ spectrum ℂ (s • complexify A), ‖μ‖ < 1 ∨
      (‖μ‖ ≤ 1 ∧ IsSemisimpleEigenvalue (s • complexify A) μ) := by
    intro μ hμ
    left
    have := spectrum.unit_smul_eq_smul (complexify A) (Units.mk0 s hs0)
    rw [Units.smul_mk0] at this
    rw [this] at hμ
    obtain ⟨ν, hν, rfl⟩ := hμ
    change ‖s * ν‖ < 1
    rw [norm_mul, hsn]
    have := hr ν hν
    rw [inv_mul_lt_iff₀ hρ0, mul_one]
    rw [hρ]; linarith
  choose C hC using fun j : Fin n => exists_bound_pow_mulVec _ hspec (Pi.single j 1)
  set K := ∑ j, |C j|
  have hK : 0 ≤ K := Finset.sum_nonneg fun j _ => abs_nonneg _
  refine ⟨max 1 (n * K), ρ, le_max_left _ _, hρ0, hρ1, fun t => ?_⟩
  have hent : ∀ i j, |(A ^ t) i j| ≤ K * ρ ^ t := by
    intro i j
    have h1 := (norm_le_pi_norm _ i).trans ((hC j t).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun j => |C j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ j))))
    rw [smul_pow, smul_mulVec, Pi.smul_apply, smul_eq_mul, norm_mul, norm_pow, hsn,
      ← abs_pow_apply_eq_norm_toℂ, inv_pow] at h1
    rwa [inv_mul_le_iff₀ (pow_pos hρ0 t), mul_comm] at h1
  refine (matNorm2_le_of_abs_apply_le _ _ (by positivity) hent).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hρ0.le t)

/-- Helper (no book label, l10:thm:dtmain): `‖Aᵗ‖₂ → 0` forces every eigenvalue to have
`|λ| < 1`. -/
lemma spectrum_lt_one_of_tendsto_matNorm2_pow (A : Matrix (Fin n) (Fin n) ℝ)
    (h : Tendsto (fun t : ℕ => matNorm2 (A ^ t)) atTop (𝓝 0)) :
    ∀ lam ∈ spectrum ℂ (complexify A), ‖lam‖ < 1 := by
  intro lam hlam
  by_contra hge
  replace hge := not_lt.1 hge
  obtain ⟨w, hw0, hw⟩ :=
    (exists_mulVec_eq_smul_iff_det (complexify A) lam).2 ((mem_spectrum_iff_det (complexify A)
        lam).1 hlam)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hw0
  have hpos : 0 < ‖w i‖ := norm_pos_iff.2 hi
  have hS : 0 < ∑ j, ‖w j‖ + 1 := by positivity
  obtain ⟨t, ht⟩ := (h.eventually (gt_mem_nhds (div_pos hpos hS))).exists
  have := norm_complexify_pow_mulVec_apply_le A t _ (fun i j => abs_apply_le_matNorm2 _ i j) w i
  rw [pow_mulVec_of_mulVec_eq_smul _ lam w hw t, Pi.smul_apply, smul_eq_mul, norm_mul,
    norm_pow] at this
  have h1 : 1 ≤ ‖lam‖ ^ t := one_le_pow₀ hge
  rw [lt_div_iff₀ hS] at ht
  have h2 := matNorm2_nonneg (A ^ t)
  have h3 : 0 ≤ ∑ j, ‖w j‖ := Finset.sum_nonneg fun j _ => norm_nonneg _
  nlinarith

/-- Helper (no book label, l10:thm:dtmain): the origin of `x(t+1) = Ax(t)` is asymptotically
stable iff `‖Aᵗ‖₂ → 0`. -/
lemma isAsymptoticallyStableDT_linear_iff_tendsto (A : Matrix (Fin n) (Fin n) ℝ) :
    IsAsymptoticallyStableDT (fun y => A *ᵥ y) Set.univ ↔
      Tendsto (fun t : ℕ => matNorm2 (A ^ t)) atTop (𝓝 0) := by
  constructor
  · rintro ⟨_, δ, hδ, h⟩
    set c := δ / 2
    have hc : 0 < c := by positivity
    have hent : ∀ i j : Fin n, Tendsto (fun t : ℕ => (A ^ t) i j) atTop (𝓝 0) := fun i j => by
      have hx₀ : Real.sqrt ((c • (Pi.single j 1 : Fin n → ℝ)) ⬝ᵥ (c • Pi.single j 1)) < δ := by
        rw [sqrt_dotProduct_smul, abs_of_pos hc]; simp [c]; linarith
      have hb := (h _ hx₀).2
      simp only [iterate_mulVec_eq_pow_mulVec, mulVec_smul, sqrt_dotProduct_smul,
        abs_of_pos hc] at hb
      have hb' := hb.const_mul c⁻¹
      simp only [mul_zero, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at hb'
      refine squeeze_zero_norm (fun t => ?_) hb'
      have : (A ^ t *ᵥ Pi.single j 1) i = (A ^ t) i j := by simp
      rw [Real.norm_eq_abs, ← this]
      exact abs_le_sqrt_dotProduct_self _ i
    have hfrob : Tendsto (fun t : ℕ => Real.sqrt (∑ i, ∑ j, (A ^ t) i j ^ 2)) atTop (𝓝 0) := by
      have : Tendsto (fun t : ℕ => Real.sqrt (∑ i, ∑ j, (A ^ t) i j ^ 2)) atTop
          (𝓝 (Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (0 : ℝ) ^ 2))) :=
        (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
          (hent i j).pow 2).sqrt
      simpa using this
    exact squeeze_zero (fun t => matNorm2_nonneg _) (fun t => matNorm2_le_frob _) hfrob
  · intro h
    obtain ⟨B, hB⟩ := h.bddAbove_range
    refine ⟨(isLyapunovStableDT_linear_iff_pow_bounded A).2 ⟨B, fun t i j =>
      (abs_apply_le_matNorm2 _ i j).trans (hB ⟨t, rfl⟩)⟩, 1, one_pos, fun x₀ _ =>
        ⟨fun _ => Set.mem_univ _, ?_⟩⟩
    simp only [iterate_mulVec_eq_pow_mulVec]
    have h1 : Tendsto (fun t : ℕ => matNorm2 (A ^ t) * Real.sqrt (x₀ ⬝ᵥ x₀)) atTop (𝓝 0) := by
      simpa using h.mul_const (Real.sqrt (x₀ ⬝ᵥ x₀))
    exact squeeze_zero (fun t => Real.sqrt_nonneg _) (fun t => sqrt_mulVec_le_matNorm2 _ _) h1

/-- Helper (no book label, l10:thm:dtmain): entrywise bounds `|xᵢⱼ| ≤ a`, `|yᵢⱼ| ≤ b` give
`|(XY)ᵢⱼ| ≤ n(ab)`. -/
lemma abs_mul_apply_le_of_abs_le (X Y : Matrix (Fin n) (Fin n) ℝ) (a b : ℝ)
    (hX : ∀ i j, |X i j| ≤ a) (hY : ∀ i j, |Y i j| ≤ b) (i j : Fin n) :
    |(X * Y) i j| ≤ n * (a * b) := by
  rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ l ∈ (Finset.univ : Finset (Fin n)), |X i l * Y l j| ≤ a * b := fun l _ => by
    rw [abs_mul]
    exact mul_le_mul (hX i l) (hY l j) (abs_nonneg _) ((abs_nonneg _).trans (hX i l))
  refine (Finset.sum_le_sum this).trans ?_
  simp

/-- Helper (no book label, l10:thm:dtmain): with `|(Aᵏ)ᵢⱼ| ≤ e` and `|yᵢⱼ| ≤ q`,
`|((Aᵀ)ᵏYAᵏ)ᵢⱼ| ≤ n(n(eq)e)`. -/
lemma abs_transpose_pow_mul_mul_pow_apply_le (A Y : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (e q : ℝ)
    (hA : ∀ i j, |(A ^ k) i j| ≤ e) (hY : ∀ i j, |Y i j| ≤ q) (i j : Fin n) :
    |(Aᵀ ^ k * Y * A ^ k) i j| ≤ n * (n * (e * q) * e) := by
  refine abs_mul_apply_le_of_abs_le _ _ _ _ (abs_mul_apply_le_of_abs_le _ _ _ _ (fun a b => ?_) hY)
    hA i j
  rw [← transpose_pow, transpose_apply]; exact hA b a

/-- Helper (no book label, l10:thm:dtmain): if `‖Aᵗ‖₂ ≤ Mρᵗ` with `ρ ∈ (0, 1)`, then for every
`Q > 0` the Stein equation `AᵀPA - P = -Q` has the unique solution `P = ∑ (Aᵀ)ᵏQAᵏ`, and
`P = Pᵀ > 0`. -/
lemma stein_solution_of_pow_bound (A : Matrix (Fin n) (Fin n) ℝ) (M ρ : ℝ) (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) (hM : ∀ t : ℕ, matNorm2 (A ^ t) ≤ M * ρ ^ t) (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q.PosDef) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ, (Pᵀ = P ∧ Aᵀ * P * A - P = -Q) ∧ P.PosDef ∧
      HasSum (fun k : ℕ => Aᵀ ^ k * Q * A ^ k) P ∧
      ∀ P' : Matrix (Fin n) (Fin n) ℝ, P'ᵀ = P' → Aᵀ * P' * A - P' = -Q → P' = P := by
  have hQs : Qᵀ = Q := transpose_eq_of_posSemidef hQ.posSemidef
  set f : ℕ → Matrix (Fin n) (Fin n) ℝ := fun k => Aᵀ ^ k * Q * A ^ k with hf
  have hent : ∀ k i j, |(A ^ k) i j| ≤ M * ρ ^ k := fun k i j =>
    (abs_apply_le_matNorm2 _ i j).trans (hM k)
  -- entries of `(Aᵀ)ᵏYAᵏ` decay like `(ρ²)ᵏ`
  have hdecay : ∀ (Y : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (i j : Fin n),
      |(Aᵀ ^ k * Y * A ^ k) i j| ≤ n * (n * (M ^ 2 * matNorm2 Y)) * (ρ ^ 2) ^ k := by
    intro Y k i j
    refine (abs_transpose_pow_mul_mul_pow_apply_le A Y k _ _ (hent k)
      (fun a b => abs_apply_le_matNorm2 Y a b) i j).trans (le_of_eq ?_)
    ring
  have hgeom : Summable fun k : ℕ => (n * (n * (M ^ 2 * matNorm2 Q))) * (ρ ^ 2) ^ k :=
    (summable_geometric_of_lt_one (by positivity) (by nlinarith)).mul_left _
  have hsum : Summable f := by
    refine Pi.summable.2 fun i => Pi.summable.2 fun j => ?_
    exact Summable.of_norm_bounded hgeom fun k => by
      rw [Real.norm_eq_abs]; exact hdecay Q k i j
  set P := ∑' k, f k
  have hP : HasSum f P := hsum.hasSum
  have hPs : Pᵀ = P := by
    refine (hP.matrix_transpose.unique ?_).symm ▸ rfl
    convert hP using 1
    funext k
    simp only [hf, transpose_mul, transpose_pow, transpose_transpose, hQs, mul_assoc]
  have hshift : HasSum (fun k => f (k + 1)) (P - Q) := by
    have := (hasSum_nat_add_iff' 1).2 hP
    simpa [hf] using this
  have hAPA : Aᵀ * P * A = P - Q := by
    refine ((hP.mul_left Aᵀ).mul_right A).unique ?_
    convert hshift using 1
    funext k
    simp only [hf]
    rw [pow_succ' Aᵀ, pow_succ A]
    simp only [mul_assoc]
  refine ⟨P, ⟨hPs, by rw [hAPA]; abel⟩, ?_, hP, fun P' _ hP' => ?_⟩
  · rw [posDef_iff_dotProduct_mulVec]
    refine ⟨by simpa [IsHermitian] using hPs, fun x hx => ?_⟩
    let L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ :=
      { toFun := fun Y => x ⬝ᵥ (Y *ᵥ x)
        map_add' := fun Y Z => by rw [add_mulVec, dotProduct_add]
        map_smul' := fun c Y => by rw [smul_mulVec, dotProduct_smul]; rfl }
    have hL := hP.map L L.continuous_of_finiteDimensional
    have hterm : ∀ k, (L ∘ f) k = (A ^ k *ᵥ x) ⬝ᵥ (Q *ᵥ (A ^ k *ᵥ x)) := fun k => by
      simp only [Function.comp, L, LinearMap.coe_mk, AddHom.coe_mk, hf]
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, ← transpose_pow,
        vecMul_transpose]
    have hQx := (posDef_iff_dotProduct_mulVec.1 hQ).2
    have h0 := le_hasSum hL 0 fun k _ => by
      rw [hterm]
      exact (posSemidef_iff_dotProduct_mulVec.1 hQ.posSemidef).2 _
    rw [hterm, pow_zero, one_mulVec] at h0
    have h1 : 0 < x ⬝ᵥ (Q *ᵥ x) := by simpa using hQx hx
    exact lt_of_lt_of_le h1 h0
  · set D := P' - P
    have hD : Aᵀ * D * A = D := by
      simp only [D, Matrix.mul_sub, Matrix.sub_mul, hAPA]
      rw [sub_eq_iff_eq_add] at hP'
      rw [hP']; abel
    have hDk : ∀ k, Aᵀ ^ k * D * A ^ k = D := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', pow_succ, show Aᵀ * Aᵀ ^ k * D * (A ^ k * A) =
          Aᵀ * (Aᵀ ^ k * D * A ^ k) * A by simp only [mul_assoc], ih, hD]
    have hD0 : ∀ i j, D i j = 0 := by
      intro i j
      have hlim : Tendsto (fun k : ℕ => n * (n * (M ^ 2 * matNorm2 D)) * (ρ ^ 2) ^ k) atTop
          (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
          (by nlinarith : ρ ^ 2 < 1)).const_mul (n * (n * (M ^ 2 * matNorm2 D)))
      have : |D i j| ≤ 0 := ge_of_tendsto' hlim fun k => by
        calc |D i j| = |(Aᵀ ^ k * D * A ^ k) i j| := by rw [hDk k]
          _ ≤ _ := hdecay D k i j
      exact abs_nonpos_iff.1 this
    have : D = 0 := by ext i j; exact hD0 i j
    exact sub_eq_zero.1 this

/-- Helper (no book label, l10:thm:dtmain): if `P > 0`, `Q > 0` solve `AᵀPA - P = -Q`, then
`‖Aᵗ‖₂ → 0`. -/
lemma tendsto_matNorm2_pow_of_stein (A P Q : Matrix (Fin n) (Fin n) ℝ) (hP : P.PosDef)
    (hQ : Q.PosDef) (hPQ : Aᵀ * P * A - P = -Q) :
    Tendsto (fun t : ℕ => matNorm2 (A ^ t)) atTop (𝓝 0) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine tendsto_const_nhds.congr fun t => le_antisymm ?_ (matNorm2_nonneg _) |>.symm
    exact matNorm2_le_of_bound _ 0 le_rfl fun v => by simp
  have hPs : Pᵀ = P := transpose_eq_of_posSemidef hP.posSemidef
  have hQs : Qᵀ = Q := transpose_eq_of_posSemidef hQ.posSemidef
  obtain ⟨eP, heP⟩ := exists_charpoly_eq_prod_of_symm P hPs
  obtain ⟨eQ, heQ⟩ := exists_charpoly_eq_prod_of_symm Q hQs
  have hb := quadForm_bounds_of_charpoly_eq_prod P hPs eP heP
  have hbQ := quadForm_bounds_of_charpoly_eq_prod Q hQs eQ heQ
  have hmin := ciInf_pos_of_forall_pos hn eP ((definite_eigenvalue_test P hPs eP heP).1.1 hP)
  have hmax : 0 < ⨆ i, eP i := hmin.trans_le (ciInf_le_ciSup_fin hn eP)
  have hqmin := ciInf_pos_of_forall_pos hn eQ ((definite_eigenvalue_test Q hQs eQ heQ).1.1 hQ)
  set pmin := ⨅ i, eP i
  set pmax := ⨆ i, eP i
  set qmin := ⨅ i, eQ i
  set r := max 0 (1 - qmin / pmax) with hr
  have hr0 : 0 ≤ r := le_max_left _ _
  have hr1 : r < 1 := max_lt one_pos (by have := div_pos hqmin hmax; linarith)
  have hxx : ∀ x : Fin n → ℝ, 0 ≤ x ⬝ᵥ x := fun x =>
    Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  have hAPA : Aᵀ * P * A = P - Q := by rw [sub_eq_iff_eq_add] at hPQ; rw [hPQ]; abel
  have hstep : ∀ x : Fin n → ℝ, (A *ᵥ x) ⬝ᵥ (P *ᵥ (A *ᵥ x)) ≤ r * (x ⬝ᵥ (P *ᵥ x)) := by
    intro x
    have he : (A *ᵥ x) ⬝ᵥ (P *ᵥ (A *ᵥ x)) = x ⬝ᵥ (P *ᵥ x) - x ⬝ᵥ (Q *ᵥ x) := by
      rw [← dotProduct_sub, ← sub_mulVec, ← hAPA, ← mulVec_mulVec,
        ← mulVec_mulVec, dotProduct_mulVec x Aᵀ, vecMul_transpose]
    rw [he]
    have h1 := (hbQ x).1
    have h2 := (hb x).2
    have h3 : qmin / pmax * (x ⬝ᵥ (P *ᵥ x)) ≤ qmin * (x ⬝ᵥ x) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hmax]; nlinarith
    have h4 : 0 ≤ x ⬝ᵥ (P *ᵥ x) := by nlinarith [(hb x).1, hxx x]
    have h5 : (1 - qmin / pmax) * (x ⬝ᵥ (P *ᵥ x)) ≤ r * (x ⬝ᵥ (P *ᵥ x)) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) h4
    nlinarith
  have hpow : ∀ (t : ℕ) (x : Fin n → ℝ),
      (A ^ t *ᵥ x) ⬝ᵥ (P *ᵥ (A ^ t *ᵥ x)) ≤ r ^ t * (x ⬝ᵥ (P *ᵥ x)) := by
    intro t
    induction t with
    | zero => intro x; simp
    | succ t ih =>
      intro x
      rw [pow_succ', ← mulVec_mulVec, pow_succ']
      refine (hstep _).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih x) hr0
  have hbd : ∀ t : ℕ, matNorm2 (A ^ t) ≤ Real.sqrt (r ^ t * (pmax / pmin)) := by
    intro t
    refine matNorm2_le_of_bound _ _ (Real.sqrt_nonneg _) fun x => ?_
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have h1 := (hb (A ^ t *ᵥ x)).1
    have h2 := (hb x).2
    have h3 := hpow t x
    have hx := hxx x
    have h4 : pmin * ((A ^ t *ᵥ x) ⬝ᵥ (A ^ t *ᵥ x)) ≤ r ^ t * pmax * (x ⬝ᵥ x) := by
      have := mul_le_mul_of_nonneg_left h2 (pow_nonneg hr0 t)
      nlinarith
    rw [show r ^ t * (pmax / pmin) * (x ⬝ᵥ x) = r ^ t * pmax * (x ⬝ᵥ x) / pmin by ring,
      le_div_iff₀ hmin]
    linarith
  have hlim : Tendsto (fun t : ℕ => Real.sqrt (r ^ t * (pmax / pmin))) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const (pmax / pmin)).sqrt
    simpa using this
  exact squeeze_zero (fun t => matNorm2_nonneg _) hbd hlim

/-- Marginal stability in discrete time: the origin of `x(t+1) = Ax(t)` is stable iff every
eigenvalue of `A` has `|λ| ≤ 1` and every eigenvalue with `|λ| = 1` is semisimple. The spectral
condition is equivalent to bounded powers `Aᵗ` by ControlLib's `Matrix.exists_bound_pow_iff`;
the system-level statement is new.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 10.7. -/
@[blueprint "thm:isLyapunovStableDT-linear-iff"
  (title := "Marginal stability of discrete-time LTI systems")
  (statement := /-- For $A \in \mathbb{R}^{n\times n}$, the origin of $x(t+1) = Ax(t)$ (on
    $D = \mathbb{R}^n$) is stable (\cref{def:isLyapunovStableDT}) if and only if every eigenvalue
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
theorem isLyapunovStableDT_linear_iff (A : Matrix (Fin n) (Fin n) ℝ) :
    IsLyapunovStableDT (fun y => A *ᵥ y) Set.univ ↔
      (∀ lam ∈ spectrum ℂ (complexify A), ‖lam‖ ≤ 1) ∧
      ∀ lam ∈ spectrum ℂ (complexify A), ‖lam‖ = 1 → IsSemisimpleEigenvalue (complexify A) lam := by
  rw [isLyapunovStableDT_linear_iff_pow_bounded]
  constructor
  · rintro ⟨B, hB⟩
    have hbd := fun t => norm_complexify_pow_mulVec_apply_le A t B (hB t)
    refine ⟨fun lam hlam => ?_, fun lam hlam hre => ?_⟩
    · by_contra hgt
      replace hgt := not_le.1 hgt
      obtain ⟨w, hw0, hw⟩ :=
        (exists_mulVec_eq_smul_iff_det (complexify A) lam).2 ((mem_spectrum_iff_det (complexify A)
            lam).1 hlam)
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hw0
      have htend : Tendsto (fun t : ℕ => ‖lam‖ ^ t * ‖w i‖) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt hgt).atTop_mul_const (norm_pos_iff.2 hi)
      obtain ⟨t, ht⟩ := (htend.eventually_gt_atTop (B * ∑ j, ‖w j‖)).exists
      have := hbd t w i
      rw [pow_mulVec_of_mulVec_eq_smul _ lam w hw t, Pi.smul_apply, smul_eq_mul, norm_mul,
        norm_pow] at this
      linarith
    · by_contra hss
      obtain ⟨w, hw2, hw1⟩ := exists_defective_vec (complexify A) lam hss
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hw1
      set u := (complexify A - lam • 1) *ᵥ w
      have hlow : ∀ t : ℕ, ((t : ℝ) + 1) * ‖u i‖ - ‖w i‖ ≤ B * ∑ j, ‖w j‖ := by
        intro t
        have := hbd (t + 1) w i
        rw [pow_succ_mulVec_of_sq_mulVec_eq_zero _ lam w hw2 t] at this
        set v := lam ^ (t + 1) • w + (((t + 1 : ℕ) : ℂ) * lam ^ t) • u with hv
        have h2 : ‖(((t + 1 : ℕ) : ℂ) * lam ^ t) • u i‖ ≤ ‖v i‖ + ‖lam ^ (t + 1) • w i‖ := by
          calc ‖(((t + 1 : ℕ) : ℂ) * lam ^ t) • u i‖ = ‖v i - lam ^ (t + 1) • w i‖ := by
                simp [hv]
            _ ≤ _ := norm_sub_le _ _
        rw [norm_smul, norm_mul, norm_pow, hre, one_pow, mul_one, norm_smul, norm_pow, hre,
          one_pow, one_mul, Complex.norm_natCast] at h2
        push_cast at h2 this
        exact (sub_le_iff_le_add.2 h2).trans (by simpa [u] using this)
      have hu : 0 < ‖u i‖ := norm_pos_iff.2 hi
      obtain ⟨t, ht⟩ := exists_nat_gt ((|B * ∑ j, ‖w j‖| + ‖w i‖ + 1) / ‖u i‖)
      have := hlow t
      rw [div_lt_iff₀ hu] at ht
      nlinarith [le_abs_self (B * ∑ j, ‖w j‖)]
  · rintro ⟨hle, hss⟩
    have hb := exists_bound_pow_mulVec (complexify A) fun μ hμ => by
      rcases (hle μ hμ).lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h.le, hss μ hμ h⟩
    choose C hC using fun j : Fin n => hb (Pi.single j 1)
    refine ⟨∑ j, |C j|, fun t i j => ?_⟩
    rw [abs_pow_apply_eq_norm_toℂ]
    exact (norm_le_pi_norm _ i).trans ((hC j t).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun j => |C j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ j))))

end S11

section PartsA

open Matrix MeasureTheory intervalIntegral Filter Topology

variable {n : ℕ}

/-! ## The chapter 10 results, one theorem per part

Each theorem below is one part of one of George's results above, stated as he states it and
proved from it. -/

-- Asymptotic stability of ẋ = Ax is global
/-- If the origin of `ẋ = Ax` is asymptotically stable, it is globally asymptotically stable:
every trajectory converges to the origin. ControlLib's `ContinuousLTI` results give the local
notions only.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 10.1. -/
@[blueprint "thm:isGloballyAsymptoticallyStable-linear-of-isAsymptoticallyStable"
  (title := "Asymptotic stability of a linear system is global")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$. If the origin of $\dot x = Ax$ on
    $\mathbb{R}^n$ is asymptotically stable (\cref{def:isAsymptoticallyStable}), it is globally
    asymptotically stable (\cref{def:isGloballyAsymptoticallyStable}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~10.1(ii).
  -/)
  (proof := /-- Asymptotic stability gives $\delta_0 > 0$ with $e^{At}x_0 \to 0$ whenever
    $\lVert x_0\rVert_2 < \delta_0$. Applied to $x_0 = (\delta_0/2)e_j$ for the standard basis
    vectors $e_j$, every column of $e^{At}$ tends to zero, so
    $\lVert e^{At}\rVert_2 \to 0$ (\cref{def:matNorm2}), and hence
    $\lVert e^{At}\rVert_2 \le Me^{-\mu t}$ for some $M$ and $\mu > 0$. For every
    $x_0 \in \mathbb{R}^n$, $t \mapsto e^{At}x_0$ is a solution on $[0, \infty)$
    (\cref{def:isODESolutionOn}), and every solution with $x(0) = x_0$ satisfies
    $\lVert x(t)\rVert_2 \le Me^{-\mu t}\lVert x_0\rVert_2 \to 0$. So the region of attraction is
    all of $\mathbb{R}^n$. -/)]
theorem isGloballyAsymptoticallyStable_linear_of_isAsymptoticallyStable
    (A : Matrix (Fin n) (Fin n) ℝ) :
    IsAsymptoticallyStable (fun y => A *ᵥ y) Set.univ →
      IsGloballyAsymptoticallyStable (fun y => A *ᵥ y) Set.univ :=
  fun h => ((isAsymptoticallyStable_linear_iff_expm_tendsto A).2 h).2

-- Quadratic Lyapunov function: stability
/-- Let `P = Pᵀ > 0` and `AᵀP + PA = -Q` with `Q = Qᵀ ≥ 0`. Then the origin of `ẋ = Ax` is stable.
The eigenvalue list `λᵢ` of `P` is the setting of the whole theorem; this part does not use it.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 10.1. -/
@[blueprint "thm:isLyapunovStable-linear-of-lyapunov-posSemidef"
  (title := "Quadratic Lyapunov function: stability")
  (statement := /-- Let $A, P, Q \in \mathbb{R}^{n\times n}$ with $P = P^{\mathsf T}$ positive
    definite, $Q = Q^{\mathsf T}$ positive semidefinite and
    \[
    A^{\mathsf T}P + PA = -Q ,
    \]
    and let $\lambda_1, \dots, \lambda_n$ be the eigenvalues of $P$ listed with repetition:
    $\chi_P(s) = \prod_i (s - \lambda_i)$. Then the origin of $\dot x = Ax$ on $\mathbb{R}^n$ is
    stable (\cref{def:isLyapunovStable}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~10.1(i).
  -/)
  (proof := /-- Every solution satisfies the bound
    \cref{thm:sqrt-dotProduct-le-of-lyapunov-posSemidef},
    $\lVert x(t)\rVert_2 \le K\lVert x(0)\rVert_2$ with $K = \sqrt{\lambda_{\max}(P) /
    \lambda_{\min}(P)}$, and $t \mapsto e^{At}x_0$ is a solution on $[0, \infty)$ from every
    $x_0$. Given $\varepsilon > 0$, $\delta = \varepsilon/(K + 1)$ then works in the definition of
    stability. -/)]
theorem isLyapunovStable_linear_of_lyapunov_posSemidef (A P Q : Matrix (Fin n) (Fin n) ℝ)
    (hP : P.PosDef) (hPQ : Aᵀ * P + P * A = -Q) (lamP : Fin n → ℝ)
    (hlamP : P.charpoly = ∏ i, (Polynomial.X - Polynomial.C (lamP i))) (hQ : Q.PosSemidef) :
    IsLyapunovStable (fun y => A *ᵥ y) Set.univ :=
  (isLyapunovStable_linear_of_lyapunov_eq A P Q hP hPQ lamP hlamP hQ).1

-- Quadratic Lyapunov function: the bound on trajectories
/-- Let `P = Pᵀ > 0` and `AᵀP + PA = -Q` with `Q = Qᵀ ≥ 0`. Every solution of `ẋ = Ax` on
`[0, ∞)` satisfies `‖x(t)‖₂ ≤ √(λ_max(P)/λ_min(P)) ‖x(0)‖₂` for all `t ≥ 0`, where `λ_max(P)` and
`λ_min(P)` are the largest and smallest entries of an eigenvalue list `λᵢ` of `P`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 10.1. -/
@[blueprint "thm:sqrt-dotProduct-le-of-lyapunov-posSemidef"
  (title := "Quadratic Lyapunov function: bound on trajectories")
  (statement := /-- Let $A, P, Q \in \mathbb{R}^{n\times n}$ with $P = P^{\mathsf T}$ positive
    definite, $Q = Q^{\mathsf T}$ positive semidefinite and $A^{\mathsf T}P + PA = -Q$. Let
    $\lambda_1, \dots, \lambda_n$ be the eigenvalues of $P$ listed with repetition,
    $\chi_P(s) = \prod_i (s - \lambda_i)$, and put $\lambda_{\max}(P) = \max_i \lambda_i$ and
    $\lambda_{\min}(P) = \min_i \lambda_i$. Then every solution $x$ of $\dot x = Ax$ on
    $[0, \infty)$ (\cref{def:isODESolutionOn}) satisfies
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
theorem sqrt_dotProduct_le_of_lyapunov_posSemidef (A P Q : Matrix (Fin n) (Fin n) ℝ)
    (hP : P.PosDef) (hPQ : Aᵀ * P + P * A = -Q) (lamP : Fin n → ℝ)
    (hlamP : P.charpoly = ∏ i, (Polynomial.X - Polynomial.C (lamP i))) (hQ : Q.PosSemidef) :
    ∀ x : ℝ → Fin n → ℝ, IsODESolutionOn (fun y => A *ᵥ y) Set.univ (Set.Ici 0) x →
      ∀ t, 0 ≤ t → Real.sqrt (x t ⬝ᵥ x t) ≤
        Real.sqrt ((⨆ i, lamP i) / (⨅ i, lamP i)) * Real.sqrt (x 0 ⬝ᵥ x 0) :=
  (isLyapunovStable_linear_of_lyapunov_eq A P Q hP hPQ lamP hlamP hQ).2

-- Quadratic Lyapunov function: the exponential bound
/-- Let `P = Pᵀ > 0` and `AᵀP + PA = -Q` with `Q = Qᵀ > 0`. Every solution of `ẋ = Ax` on
`[0, ∞)` satisfies `‖x(t)‖₂ ≤ √(λ_max(P)/λ_min(P)) e^{-μt} ‖x(0)‖₂` for all `t ≥ 0`, with
`μ = λ_min(Q)/(2λ_max(P))`, the extreme eigenvalues read off eigenvalue lists of `P` and `Q`.
Global exponential stability itself is ControlLib's `isHurwitz_of_posDef_neg_lyapunovResidual`
with `locallyExponentiallyStable_iff_isHurwitz`; this part adds the explicit constants.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 10.1. -/
@[blueprint "thm:sqrt-dotProduct-le-exp-of-lyapunov-posDef"
  (title := "Quadratic Lyapunov function: exponential bound on trajectories")
  (statement := /-- Let $A, P, Q \in \mathbb{R}^{n\times n}$ with $P = P^{\mathsf T}$ and
    $Q = Q^{\mathsf T}$ positive definite and $A^{\mathsf T}P + PA = -Q$. Let
    $\lambda_1, \dots, \lambda_n$ and $\nu_1, \dots, \nu_n$ be the eigenvalues of $P$ and of $Q$
    listed with repetition, $\chi_P(s) = \prod_i (s - \lambda_i)$ and
    $\chi_Q(s) = \prod_i (s - \nu_i)$, and put $\lambda_{\max}(P) = \max_i \lambda_i$,
    $\lambda_{\min}(P) = \min_i \lambda_i$ and $\lambda_{\min}(Q) = \min_i \nu_i$. Then every
    solution $x$ of $\dot x = Ax$ on $[0, \infty)$ (\cref{def:isODESolutionOn}) satisfies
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
theorem sqrt_dotProduct_le_exp_of_lyapunov_posDef (A P Q : Matrix (Fin n) (Fin n) ℝ)
    (hP : P.PosDef) (hPQ : Aᵀ * P + P * A = -Q) (lamP lamQ : Fin n → ℝ)
    (hlamP : P.charpoly = ∏ i, (Polynomial.X - Polynomial.C (lamP i)))
    (hlamQ : Q.charpoly = ∏ i, (Polynomial.X - Polynomial.C (lamQ i))) (hQ : Q.PosDef) :
    ∀ x : ℝ → Fin n → ℝ, IsODESolutionOn (fun y => A *ᵥ y) Set.univ (Set.Ici 0) x →
      ∀ t, 0 ≤ t → Real.sqrt (x t ⬝ᵥ x t) ≤
        Real.sqrt ((⨆ i, lamP i) / (⨅ i, lamP i)) *
          Real.exp (-((⨅ i, lamQ i) / (2 * ⨆ i, lamP i)) * t) * Real.sqrt (x 0 ⬝ᵥ x 0) :=
  (isGloballyExponentiallyStable_linear_of_lyapunov_eq A P Q hP hPQ lamP lamQ hlamP hlamQ hQ).2

-- Polynomial-times-exponential growth bound on e^{At}
/-- Let `α` be the largest real part of an eigenvalue of `A ∈ ℝⁿˣⁿ`. There is a polynomial `p`
with nonnegative coefficients and degree less than `n` such that `‖e^{At}‖₂ ≤ p(t)e^{αt}` for all
`t ≥ 0`. (The weaker bound `‖e^{At}‖₂ ≤ M_β e^{βt}` for `β > α` is ControlLib's
`IsHurwitzWithRate.exists_norm_toEuclideanCLM_exp_le`.)

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 10.1. -/
@[blueprint "thm:exists-poly-matNorm2-exp-smul-le"
  (title := "Growth bound on the exponential")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and let $\alpha$ be the largest real part
    of an eigenvalue of $A$: $\alpha = \operatorname{Re}\lambda$ for some $\lambda \in \sigma(A)$,
    and $\operatorname{Re}\lambda \le \alpha$ for every $\lambda \in \sigma(A)$, the spectrum of
    the complexification of $A$ (\cref{def:matrix-complexify}). Then there is a real polynomial
    $p$ with nonnegative coefficients and degree less than $n$ (the zero polynomial allowed) such
    that (\cref{def:matNorm2})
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
theorem exists_poly_matNorm2_exp_smul_le (A : Matrix (Fin n) (Fin n) ℝ) (α : ℝ)
    (hα : IsGreatest ((fun lam : ℂ => lam.re) '' spectrum ℂ (complexify A)) α) :
    ∃ p ∈ Polynomial.degreeLT ℝ n, (∀ k, 0 ≤ p.coeff k) ∧
      ∀ t, 0 ≤ t → matNorm2 (NormedSpace.exp ((t : ℝ) • A)) ≤ p.eval t * Real.exp (α * t) := by
  obtain ⟨p, hc, hd, hb⟩ := (matNorm2_expm_le_poly_mul_exp A α hα).1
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
eigenvalue with `Re λ = 0` is semisimple.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 10.4. -/
@[blueprint "thm:isLyapunovStable-linear-iff-re-nonpos-semisimple"
  (title := "Stability from the eigenvalues")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and let $\sigma(A)$ be the spectrum of
    its complexification (\cref{def:matrix-complexify}). The origin of $\dot x = Ax$ on
    $\mathbb{R}^n$ is stable (\cref{def:isLyapunovStable}) if and only if
    $\operatorname{Re}\lambda \le 0$ for every $\lambda \in \sigma(A)$ and every
    $\lambda \in \sigma(A)$ with $\operatorname{Re}\lambda = 0$ is a semisimple eigenvalue of the
    complexification (\cref{def:isSemisimpleEigenvalue}).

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
theorem isLyapunovStable_linear_iff_re_nonpos_semisimple (A : Matrix (Fin n) (Fin n) ℝ) :
    IsLyapunovStable (fun y => A *ᵥ y) Set.univ ↔
      (∀ lam ∈ spectrum ℂ (complexify A), lam.re ≤ 0) ∧
      ∀ lam ∈ spectrum ℂ (complexify A), lam.re = 0 → IsSemisimpleEigenvalue (complexify A) lam :=
  (linear_stability_classification A).2.1

-- Instability of ẋ = Ax from the eigenvalues
/-- The origin of `ẋ = Ax` is unstable iff some eigenvalue of `A` has `Re λ > 0` or some
eigenvalue with `Re λ = 0` is not semisimple.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 10.4. -/
@[blueprint "thm:not-isLyapunovStable-linear-iff-re-pos-or-defective"
  (title := "Instability from the eigenvalues")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and let $\sigma(A)$ be the spectrum of
    its complexification (\cref{def:matrix-complexify}). The origin of $\dot x = Ax$ on
    $\mathbb{R}^n$ is not stable (\cref{def:isLyapunovStable}) if and only if some
    $\lambda \in \sigma(A)$ has $\operatorname{Re}\lambda > 0$, or some $\lambda \in \sigma(A)$
    with $\operatorname{Re}\lambda = 0$ is not a semisimple eigenvalue of the complexification
    (\cref{def:isSemisimpleEigenvalue}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~10.4(iii).
  -/)
  (proof := /-- Negate both sides of
    \cref{thm:isLyapunovStable-linear-iff-re-nonpos-semisimple}. -/)]
theorem not_isLyapunovStable_linear_iff_re_pos_or_defective (A : Matrix (Fin n) (Fin n) ℝ) :
    ¬ IsLyapunovStable (fun y => A *ᵥ y) Set.univ ↔
      (∃ lam ∈ spectrum ℂ (complexify A), 0 < lam.re) ∨
      ∃ lam ∈ spectrum ℂ (complexify A), lam.re = 0 ∧ ¬ IsSemisimpleEigenvalue (complexify A) lam :=
  (linear_stability_classification A).2.2

end PartsA

section PartsB

open Matrix MeasureTheory intervalIntegral Filter Topology

variable {n : ℕ}

/-! ## The chapter 10 results, one theorem per part

Each theorem below is one part of one of George's results above, proved from it. The four parts
of the integral formula (Theorem 10.2) are stated in the generality of George's helpers
`lyapunov_integral_aux` and `lyapunov_unique_aux`: `A` Hurwitz instead of the origin of `ẋ = Ax`
asymptotically stable (equivalent, Theorem 10.3), and `Q` symmetric instead of positive
definite. -/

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

-- Every symmetric solution of the Lyapunov equation is the Lyapunov integral
/-- For a Hurwitz `A` and a symmetric `Q`, every symmetric solution `P` of `AᵀP + PA = -Q` equals
the Lyapunov integral `∫_0^∞ e^{Aᵀt} Q e^{At} dt` (entrywise over `(0, ∞)`). For `Q > 0`,
ControlLib's `IsHurwitz.exists_posDef_unique_solution_continuous_lyapunov` gives uniqueness among
all matrices, but not this formula.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 10.2. -/
@[blueprint "thm:eq-integral-exp-transpose-mul-mul-exp-of-lyapunov-eq"
  (title := "The Lyapunov integral formula")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ be Hurwitz (\cref{def:stability-isHurwitz})
    and let $Q = Q^{\mathsf{T}} \in \mathbb{R}^{n\times n}$. If $P = P^{\mathsf{T}}$ satisfies
    $A^{\mathsf{T}} P + PA = -Q$, then
    \[
    P = \int_0^\infty e^{A^{\mathsf{T}} t}\,Q\,e^{At}\,dt ,
    \]
    the integral taken entry by entry over $(0, \infty)$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~10.2.
  -/)
  (proof := /-- The integral $P_0$ is a symmetric solution
    (\cref{thm:transpose-integral-exp-transpose-mul-mul-exp},
    \cref{thm:integral-exp-transpose-mul-mul-exp-solves-lyapunov}). By
    \cref{thm:integral-quadForm-exp-smul-mulVec-eq}, every solution $P'$ has
    $x_0^{\mathsf{T}} P'x_0 = \int_0^\infty x(t)^{\mathsf{T}} Qx(t)\,dt$ with $x(t) = e^{At}x_0$,
    so $P$ and $P_0$ have the same quadratic form. Two symmetric matrices with the same quadratic
    form are equal (polarization). -/)]
theorem eq_integral_exp_transpose_mul_mul_exp_of_lyapunov_eq (A Q P : Matrix (Fin n) (Fin n) ℝ)
    (hA : IsHurwitz A) (hQ : Qᵀ = Q) (hP : Pᵀ = P) (hPQ : Aᵀ * P + P * A = -Q) :
    P = Matrix.of fun i j => ∫ t in Set.Ioi 0,
      (NormedSpace.exp ((t : ℝ) • Aᵀ) * Q * NormedSpace.exp ((t : ℝ) • A)) i j :=
  lyapunov_unique_aux A Q _ P hA hQ (lyapunov_integral_aux A Q hA hQ).2.1 hP
    (lyapunov_integral_aux A Q hA hQ).2.2 hPQ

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

-- Instability from the Lyapunov equation
/-- Let `P = Pᵀ` solve `AᵀP + PA = -Q` with `Q > 0`, and let `P` have a negative eigenvalue
`μ`. Then the origin of `ẋ = Ax` is not stable (`IsLyapunovStable`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 10.4. -/
@[blueprint "thm:not-isLyapunovStable-of-lyapunov-eq-of-neg-eigenvalue"
  (title := "Instability from the Lyapunov equation")
  (latexEnv := "lemma")
  (statement := /-- Let $A, P, Q \in \mathbb{R}^{n\times n}$ with $P = P^{\mathsf{T}}$,
    $Q = Q^{\mathsf{T}} > 0$ and
    \[
    A^{\mathsf{T}} P + PA = -Q ,
    \]
    and let $\mu < 0$ be an eigenvalue of $P$ (an eigenvalue of $P$ viewed as a complex matrix,
    \cref{def:matrix-complexify}). Then the origin of $\dot x = Ax$ on $\mathbb{R}^n$ is not
    stable (\cref{def:isLyapunovStable}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~10.4.
  -/)
  (proof := /-- By \cref{thm:exists-near-zero-tendsto-atTop-of-lyapunov-eq} there are initial
    states in every ball $\lVert x_0\rVert_2 < \delta$ from which a solution exists
    ($x(t) = e^{At}x_0$) and every solution has $\lVert x(t)\rVert_2 \to \infty$. Such a solution
    leaves the ball $\lVert x\rVert_2 < 1$, so no $\delta$ works for $\varepsilon = 1$. -/)]
theorem not_isLyapunovStable_of_lyapunov_eq_of_neg_eigenvalue (A P Q : Matrix (Fin n) (Fin n) ℝ)
    (hP : Pᵀ = P) (hQ : Q.PosDef) (hPQ : Aᵀ * P + P * A = -Q) (μ : ℝ) (hμ : μ < 0)
    (hμP : (μ : ℂ) ∈ spectrum ℂ (complexify P)) :
    ¬ IsLyapunovStable (fun y => A *ᵥ y) Set.univ :=
  (not_isLyapunovStable_linear_of_lyapunov_eq A P Q hP hQ hPQ ⟨μ, hμ, hμP⟩).1

-- Trajectories escape to infinity from arbitrarily close to the origin
/-- Let `P = Pᵀ` solve `AᵀP + PA = -Q` with `Q > 0`, and let `P` have a negative eigenvalue
`μ`. Then in every ball `‖x₀‖₂ < δ` there is an initial state from which every solution of
`ẋ = Ax` on `[0, ∞)` has `‖x(t)‖₂ → ∞`. A solution from every `x₀` exists, `x(t) = e^{At}x₀`
(`isODESolutionOn_linear_expm`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 10.4. -/
@[blueprint "thm:exists-near-zero-tendsto-atTop-of-lyapunov-eq"
  (title := "Trajectories escaping to infinity")
  (latexEnv := "lemma")
  (statement := /-- Let $A, P, Q \in \mathbb{R}^{n\times n}$ with $P = P^{\mathsf{T}}$,
    $Q = Q^{\mathsf{T}} > 0$ and $A^{\mathsf{T}} P + PA = -Q$, and let $\mu < 0$ be an eigenvalue
    of $P$ (an eigenvalue of $P$ viewed as a complex matrix, \cref{def:matrix-complexify}). Then
    for every $\delta > 0$ there is $x_0 \in \mathbb{R}^n$ with $\lVert x_0\rVert_2 < \delta$ such
    that every solution $x$ of $\dot x = Ax$ on $[0, \infty)$ (\cref{def:isODESolutionOn}) with
    $x(0) = x_0$ satisfies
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
theorem exists_near_zero_tendsto_atTop_of_lyapunov_eq (A P Q : Matrix (Fin n) (Fin n) ℝ)
    (hP : Pᵀ = P) (hQ : Q.PosDef) (hPQ : Aᵀ * P + P * A = -Q) (μ : ℝ) (hμ : μ < 0)
    (hμP : (μ : ℂ) ∈ spectrum ℂ (complexify P)) (δ : ℝ) (hδ : 0 < δ) :
    ∃ x₀ : Fin n → ℝ, Real.sqrt (x₀ ⬝ᵥ x₀) < δ ∧
      ∀ x, IsODESolutionOn (fun y => A *ᵥ y) Set.univ (Set.Ici 0) x → x 0 = x₀ →
        Tendsto (fun t => Real.sqrt (x t ⬝ᵥ x t)) atTop atTop := by
  obtain ⟨x₀, hx₀, -, hesc⟩ :=
    (not_isLyapunovStable_linear_of_lyapunov_eq A P Q hP hQ hPQ ⟨μ, hμ, hμP⟩).2 δ hδ
  exact ⟨x₀, hx₀, hesc⟩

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

open Matrix Filter Topology

variable {n : ℕ}

-- The discrete Lyapunov solution as a series
/-- If `A` is Schur and `Q > 0`, the symmetric solution `P` of the discrete Lyapunov equation
`AᵀPA - P = -Q` is the sum of the series `∑_{k ≥ 0} (Aᵀ)ᵏ Q Aᵏ`. The existence, uniqueness and
positive definiteness of `P` are ControlLib's `isSchur_iff_forall_posDef_exists_discrete_solution`;
only the series formula is new.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 10.7. -/
@[blueprint "thm:hasSum-transpose-pow-mul-mul-pow-of-isSchur"
  (title := "The discrete Lyapunov solution as a series")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ be Schur (\cref{def:stability-isSchur}) and
    let $Q = Q^{\mathsf{T}} > 0$. If $P = P^{\mathsf{T}}$ satisfies $A^{\mathsf{T}} P A - P = -Q$,
    then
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
    (hA : IsSchur A) (Q P : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosDef) (hPsymm : Pᵀ = P)
    (hP : Aᵀ * P * A - P = -Q) :
    HasSum (fun k : ℕ => Aᵀ ^ k * Q * A ^ k) P := by
  obtain ⟨M, ρ, -, hρ0, hρ1, hM⟩ :=
    matNorm2_pow_le_of_spectrum_lt_one A ((isSchur_iff_forall_mem_spectrum A).1 hA)
  obtain ⟨P₀, -, -, hsum, huniq⟩ := stein_solution_of_pow_bound A M ρ hρ0 hρ1 hM Q hQ
  rw [huniq P hPsymm hP]
  exact hsum

-- Lyapunov's indirect method
/-- Lyapunov's indirect method: if `f` is `C¹` on an open `D ∋ 0` with `f(0) = 0` and its Jacobian
`A = ∂f/∂x(0)` is Hurwitz, the origin of `ẋ = f(x)` on `D` is exponentially stable (solutions
from near the origin exist for all `t ≥ 0`). Unlike ControlLib's
`hurwitz_linearization_locally_exponentially_stable`, `f` need only be `C¹` on `D`, not on all of
`ℝⁿ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 10.8. -/
@[blueprint "thm:isExponentiallyStable-of-isHurwitz-jacX"
  (title := "Lyapunov's indirect method")
  (statement := /-- Let $D \subseteq \mathbb{R}^n$ be open with $0 \in D$, let
    $f : \mathbb{R}^n \to \mathbb{R}^n$ be continuously differentiable on $D$ with $f(0) = 0$, and
    let $A = \frac{\partial f}{\partial x}(0)$ (\cref{def:jacX}). If $A$ is Hurwitz
    (\cref{def:stability-isHurwitz}), the origin of $\dot x = f(x)$ on $D$ is exponentially
    stable (\cref{def:isExponentiallyStable}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~10.8.
  -/)
  (proof := /-- Take the solution $P > 0$ of $A^{\mathsf{T}} P + PA = -I$ and $V(x) =
    x^{\mathsf{T}} P x$. Writing $f(x) = Ax + r(x)$ with $\lVert r(x)\rVert_2 / \lVert x\rVert_2
    \to 0$, one gets $\dot V(x) = -\lVert x\rVert_2^2 + 2x^{\mathsf{T}} P r(x) \le
    -\tfrac12\lVert x\rVert_2^2$ on a small ball $B_\eta \subseteq D$
    (\cref{thm:exists-ball-lieDeriv-quadForm-le-of-isHurwitz-jacX}). With
    $\lambda_{\min}(P)\lVert x\rVert_2^2 \le V(x) \le \lambda_{\max}(P)\lVert x\rVert_2^2$,
    \cref{thm:isExponentiallyStable-of-quadratic-bounds} on $B_\eta$ gives exponential
    stability. -/)]
theorem isExponentiallyStable_of_isHurwitz_jacX (D : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (hD : IsOpen D)
    (h0 : (0 : Fin n → ℝ) ∈ D) (hf : ContDiffOn ℝ 1 f D) (hf0 : f 0 = 0)
    (hA : A = jacX (fun x (_ : Fin 0 → ℝ) => f x) 0 0) (hHur : IsHurwitz A) :
    IsExponentiallyStable f D :=
  (lyapunov_indirect_method D f A hD h0 hf hf0 hA
    ((isHurwitz_iff_forall_mem_spectrum A).1 hHur)).1

-- The Lyapunov decrease near the origin
open Polynomial (X C) in
/-- In Lyapunov's indirect method, if `P > 0` solves `AᵀP + PA = -I` (with eigenvalues `lamP`),
then `V(x) = xᵀPx` satisfies `V̇(x) ≤ -½‖x‖₂²` on a ball `B_η` contained in `D`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 10.8. -/
@[blueprint "thm:exists-ball-lieDeriv-quadForm-le-of-isHurwitz-jacX"
  (title := "The Lyapunov decrease near the origin")
  (statement := /-- Under the hypotheses of \cref{thm:isExponentiallyStable-of-isHurwitz-jacX},
    let $P = P^{\mathsf{T}} > 0$ satisfy $A^{\mathsf{T}} P + PA = -I$, with characteristic
    polynomial $\chi_P(s) = \prod_{i=1}^n (s - \lambda_i)$, and let $V(x) = x^{\mathsf{T}} P x$.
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
theorem exists_ball_lieDeriv_quadForm_le_of_isHurwitz_jacX (D : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (hD : IsOpen D)
    (h0 : (0 : Fin n → ℝ) ∈ D) (hf : ContDiffOn ℝ 1 f D) (hf0 : f 0 = 0)
    (hA : A = jacX (fun x (_ : Fin 0 → ℝ) => f x) 0 0) (hHur : IsHurwitz A)
    (P : Matrix (Fin n) (Fin n) ℝ) (lamP : Fin n → ℝ) (hP : P.PosDef)
    (hPA : Aᵀ * P + P * A = -1) (hlam : P.charpoly = ∏ i, (X - C (lamP i))) :
    ∃ η > 0, ∀ x : Fin n → ℝ, Real.sqrt (x ⬝ᵥ x) < η →
      x ∈ D ∧ lieDeriv (fun y => y ⬝ᵥ (P *ᵥ y)) f x ≤ -(1 / 2) * (x ⬝ᵥ x) :=
  ((lyapunov_indirect_method D f A hD h0 hf hf0 hA
    ((isHurwitz_iff_forall_mem_spectrum A).1 hHur)).2 P lamP hP hPA hlam).1

-- The explicit exponential bound of the indirect method
open Polynomial (X C) in
/-- In Lyapunov's indirect method, if `P > 0` solves `AᵀP + PA = -I` and has eigenvalues `lamP`,
every solution starting in some neighbourhood of the origin obeys
`‖x(t)‖₂ ≤ √(λ_max(P)/λ_min(P)) e^{-t/(4λ_max(P))} ‖x(0)‖₂` for all `t ≥ 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 10.8. -/
@[blueprint "thm:exists-nhds-sqrt-dotProduct-le-of-isHurwitz-jacX"
  (title := "The explicit exponential bound of the indirect method")
  (statement := /-- Under the hypotheses of \cref{thm:isExponentiallyStable-of-isHurwitz-jacX},
    let $P = P^{\mathsf{T}} > 0$ satisfy $A^{\mathsf{T}} P + PA = -I$, with characteristic
    polynomial $\chi_P(s) = \prod_{i=1}^n (s - \lambda_i)$, and put
    $\lambda_{\max}(P) = \max_i \lambda_i$, $\lambda_{\min}(P) = \min_i \lambda_i$. Then there is a
    neighbourhood $U$ of the origin such that for every $x_0 \in U$, every solution $x$ on
    $[0, \infty)$ in $D$ (\cref{def:isODESolutionOn}) with $x(0) = x_0$ satisfies
    \[
    \lVert x(t)\rVert_2 \le \sqrt{\frac{\lambda_{\max}(P)}{\lambda_{\min}(P)}}\;
    e^{-t/(4\lambda_{\max}(P))}\lVert x_0\rVert_2
    \qquad \text{for all } t \ge 0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~10.8.
  -/)
  (proof := /-- On the ball of \cref{thm:exists-ball-lieDeriv-quadForm-le-of-isHurwitz-jacX},
    $V(x) = x^{\mathsf{T}} P x$ satisfies $\lambda_{\min}(P)\lVert x\rVert_2^2 \le V(x) \le
    \lambda_{\max}(P)\lVert x\rVert_2^2$ and $\dot V(x) \le -\tfrac12\lVert x\rVert_2^2$, so
    \cref{thm:exists-nhds-sqrt-dotProduct-le-of-quadratic-bounds} applies with
    $c_1 = \lambda_{\min}(P)$, $c_2 = \lambda_{\max}(P)$, $c_3 = \tfrac12$, giving the rate
    $c_3/(2c_2) = 1/(4\lambda_{\max}(P))$. -/)]
theorem exists_nhds_sqrt_dotProduct_le_of_isHurwitz_jacX (D : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (hD : IsOpen D)
    (h0 : (0 : Fin n → ℝ) ∈ D) (hf : ContDiffOn ℝ 1 f D) (hf0 : f 0 = 0)
    (hA : A = jacX (fun x (_ : Fin 0 → ℝ) => f x) 0 0) (hHur : IsHurwitz A)
    (P : Matrix (Fin n) (Fin n) ℝ) (lamP : Fin n → ℝ) (hP : P.PosDef)
    (hPA : Aᵀ * P + P * A = -1) (hlam : P.charpoly = ∏ i, (X - C (lamP i))) :
    ∃ U ∈ 𝓝 (0 : Fin n → ℝ), ∀ x₀ ∈ U,
      ∀ x, IsODESolutionOn f D (Set.Ici 0) x → x 0 = x₀ → ∀ t, 0 ≤ t →
        Real.sqrt (x t ⬝ᵥ x t) ≤ Real.sqrt ((⨆ i, lamP i) / (⨅ i, lamP i)) *
          Real.exp (-(t / (4 * ⨆ i, lamP i))) * Real.sqrt (x₀ ⬝ᵥ x₀) := by
  obtain ⟨U, hU, h⟩ := ((lyapunov_indirect_method D f A hD h0 hf hf0 hA
    ((isHurwitz_iff_forall_mem_spectrum A).1 hHur)).2 P lamP hP hPA hlam).2
  exact ⟨U, hU, fun x₀ hx₀ => (h x₀ hx₀).2⟩

end PartsC

end LinearSystems
