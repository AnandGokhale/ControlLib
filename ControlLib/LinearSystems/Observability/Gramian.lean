/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas, Anand Gokhale
-/
module

public import ControlLib.LinearSystems.IOStability
public import ControlLib.LinearSystems.Controllability.Gramian
public import ControlLib.LinearSystems.Observability.Observability
public import ControlLib.LinearSystems.Observability.Hautus
public import Architect

/-!
# Observability of linear systems

Chapter 14 of Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*:
observability of `ẋ = Ax`, `y = Cx` on `[0, T]`; the observability operator and its adjoint, the
observability Gramian and least-squares reconstruction of the initial state; the Kalman rank,
PBH and Jordan-form tests; the observable canonical form; the infinite-horizon Gramian;
discrete-time observability and reconstructibility; duality with controllability; observability
of linear time-varying systems.

George Pappas's statements and proofs, copied from LinearSystems. ControlLib's `IsObservable`
(`Observability/Defs.lean`) is the algebraic rank condition; George's `ObservableOn` is the
continuous-time notion (the output on `[0, T]` determines the initial state), and the results
here connect the two. Duality goes through the chapter 13 port
(`Controllability/Gramian.lean`). See the book-port technical-debt notes.
-/

@[expose] public section

namespace LinearSystems

/-! ## From `Foundations/Matrix.lean` -/

section S0

open Matrix MeasureTheory intervalIntegral Filter Topology ProbabilityTheory
open scoped Matrix
variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Helper (no book label): `(a - b) ⬝ (a - b) = a ⬝ a - 2 b ⬝ a + b ⬝ b`. -/
lemma sub_dotProduct_sub_self (a b : Fin p → ℝ) :
    (a - b) ⬝ᵥ (a - b) = a ⬝ᵥ a - 2 * (b ⬝ᵥ a) + b ⬝ᵥ b := by
  simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm a b]
  ring

/-- Helper (no book label): `[X; Y]ᵀ = [Xᵀ, Yᵀ]`. -/
lemma transpose_fromRows' {k l r : ℕ} {R : Type*} (X : Matrix (Fin k) (Fin r) R)
    (Y : Matrix (Fin l) (Fin r) R) : (fromRows X Y)ᵀ = fromCols Xᵀ Yᵀ := by
  ext i (j | j) <;> rfl

/-- Helper (no book label, l14:ex:duality): `(PM)ᵢⱼ = M_{n+1-i, j}` for the antidiagonal
permutation `P`. -/
lemma revMat_mul_apply {κ : Type*} (M : Matrix (Fin n) κ ℝ) (i : Fin n) (j : κ) :
    ((Matrix.of fun i j : Fin n => if j = Fin.rev i then (1 : ℝ) else 0) * M) i j =
      M (Fin.rev i) j := by
  rw [Matrix.mul_apply]
  simp

/-- Helper (no book label, l14:ex:duality): `(MP)ᵢⱼ = M_{i, n+1-j}` for the antidiagonal
permutation `P`. -/
lemma mul_revMat_apply {k : ℕ} (M : Matrix (Fin k) (Fin n) ℝ) (i : Fin k) (j : Fin n) :
    (M * Matrix.of fun i j : Fin n => if j = Fin.rev i then (1 : ℝ) else 0) i j =
      M i (Fin.rev j) := by
  have h : ∀ l : Fin n, (j = Fin.rev l) ↔ (l = Fin.rev j) := fun l => by
    rw [Fin.ext_iff, Fin.ext_iff, Fin.val_rev, Fin.val_rev]
    omega
  rw [Matrix.mul_apply]
  simp [h]

/-- Helper (no book label, l14:ex:duality): the antidiagonal permutation is an involution. -/
lemma revMat_mul_self :
    (Matrix.of fun i j : Fin n => if j = Fin.rev i then (1 : ℝ) else 0) *
      (Matrix.of fun i j : Fin n => if j = Fin.rev i then (1 : ℝ) else 0) = 1 := by
  ext i j
  rw [revMat_mul_apply, of_apply, Matrix.one_apply, Fin.rev_rev]
  simp only [eq_comm]

/-- Helper (no book label, l14:ex:duality): the antidiagonal permutation is symmetric. -/
lemma revMat_transpose :
    (Matrix.of fun i j : Fin n => if j = Fin.rev i then (1 : ℝ) else 0)ᵀ =
      Matrix.of fun i j : Fin n => if j = Fin.rev i then (1 : ℝ) else 0 := by
  ext i j
  simp only [transpose_apply, of_apply]
  congr 1
  rw [Fin.ext_iff, Fin.ext_iff, Fin.val_rev, Fin.val_rev]
  apply propext
  omega

/-- Helper (no book label, l14:thm:dt): a matrix with `n` columns has rank `n` iff its kernel
is trivial. -/
lemma rank_eq_iff_mulVec {ι : Type} [Finite ι] (M : Matrix ι (Fin n) ℝ) :
    M.rank = n ↔ ∀ x, M *ᵥ x = 0 → x = 0 := by
  have := Fintype.ofFinite ι
  rw [← rank_transpose, rank_eq_iff_vecMul]
  simp only [vecMul_transpose]

end S0

/-! ## From `Foundations/Integrals.lean` -/

section S1

open Matrix MeasureTheory intervalIntegral Filter Topology ProbabilityTheory
open scoped Matrix
variable {n m p : ℕ}
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Helper (no book label): `t ↦ y(t) ⬝ w(t)` is continuous on `s` when `y` and `w` are. -/
lemma continuousOn_dotProduct {s : Set ℝ} {y w : ℝ → Fin p → ℝ} (hy : ContinuousOn y s)
    (hw : ContinuousOn w s) : ContinuousOn (fun t => y t ⬝ᵥ w t) s := by
  simp only [dotProduct]
  exact continuousOn_finsetSum _ fun i _ =>
    ((continuous_apply i).comp_continuousOn hy).mul ((continuous_apply i).comp_continuousOn hw)

/-- Helper (no book label): `t ↦ M(t)v(t)` is continuous on `s` when `M` and `v` are. -/
lemma continuousOn_mulVec {k l : ℕ} {s : Set ℝ} {M : ℝ → Matrix (Fin k) (Fin l) ℝ}
    {v : ℝ → Fin l → ℝ} (hM : ContinuousOn M s) (hv : ContinuousOn v s) :
    ContinuousOn (fun t => M t *ᵥ v t) s :=
  continuousOn_pi.mpr fun i => continuousOn_dotProduct ((continuous_apply i).comp_continuousOn hM)
      hv

/-- A signal continuous on `[0, T]` is admissible on `[0, T]` (square integrable on `(0, T]`):
the signal space `𝒴_T` of the observability operator lies in the input space `𝒰_T` of the
reachability operator of the dual pair.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 14.10. -/
@[blueprint "thm:admissible-of-continuousOn"
  (title := "Continuous signals are admissible")
  (latexEnv := "lemma")
  (statement := /-- Let $T \in \mathbb{R}$ and let $y : \mathbb{R} \to \mathbb{R}^p$ be continuous
    on $[0, T]$. Then $y$ is admissible on $[0, T]$ (\cref{def:admissible}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~14.10.
  -/)
  (proof := /-- $y$ is bounded on the compact interval $[0, T]$ and measurable on $(0, T]$, so
    it is essentially bounded there, and on the finite measure space $(0, T]$ an essentially
    bounded function is square integrable. -/)]
lemma admissible_of_continuousOn {T : ℝ} {y : ℝ → Fin p → ℝ}
    (hy : ContinuousOn y (Set.Icc 0 T)) : Admissible T y := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn hy
  have htop : MemLp y ⊤ (volume.restrict (Set.Ioc 0 T)) :=
    memLp_top_of_bound ((hy.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      K (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => hK t (Set.Ioc_subset_Icc_self ht))
  exact htop.mono_exponent le_top

end S1

/-! ## From `Foundations/JordanForm.lean` -/

section S2

open Matrix MeasureTheory intervalIntegral Filter Topology ProbabilityTheory
open scoped Matrix
variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- For a matrix `J` in Jordan form (`IsJordanForm`) and `μ ∈ ℂ`, the indices of the first
columns of the Jordan blocks of `J` for the eigenvalue `μ`: the `j` with `J j j = μ` whose
entry `J (j-1) j` just above the diagonal (if there is one) is `0`. It is the column counterpart
of `jordanLastRows`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 14.9. -/
@[blueprint "def:jordanFirstCols"
  (title := "First columns of the Jordan blocks for an eigenvalue")
  (statement := /-- Let $J \in \mathbb{C}^{n\times n}$ and $\mu \in \mathbb{C}$. The set of
    \emph{first columns of the Jordan blocks of $J$ for $\mu$} is
    \[
    \{\, j \in \{1, \dots, n\} : J_{jj} = \mu \text{ and } J_{j-1,j} = 0 \text{ if } j > 1 \,\} .
    \]
    When $J$ is in Jordan form (\cref{def:isJordanForm}), these are exactly the indices of the
    first columns of the Jordan blocks of $J$ with eigenvalue $\mu$, one per block. It is the
    column counterpart of \cref{def:jordanLastRows}.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~14.9.
  -/)]
noncomputable def jordanFirstCols (J : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j => J j j = μ ∧ ∀ i : Fin n, (j : ℕ) = (i : ℕ) + 1 → J i j = 0

end S2

/-! ## From `Foundations/MatrixExp.lean` -/

section S3

open Matrix MeasureTheory intervalIntegral Filter Topology ProbabilityTheory
open scoped Matrix
variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Helper (no book label): `Ce^{At}x`, read as a row vector, is `xᵀe^{Aᵀt}Cᵀ`. -/
lemma vecMul_expm_transpose (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (t : ℝ) (x : Fin n → ℝ) : x ᵥ* (NormedSpace.exp ((t : ℝ) • Aᵀ) * Cᵀ) = C *ᵥ (NormedSpace.exp
        ((t : ℝ) • A) *ᵥ x) := by
  rw [← expm_transpose, ← transpose_mul, vecMul_transpose, mulVec_mulVec]

end S3

/-! ## From `Foundations/Spectrum.lean` -/

section S5

open Matrix MeasureTheory intervalIntegral Filter Topology ProbabilityTheory
open scoped Matrix
variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Helper (no book label, l14:thm:pbhrank): `rank [sI - A; C] = rank [sI - Aᵀ, Cᵀ]`. -/
lemma rank_fromRows_eq (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (s : ℂ) :
    (fromRows (s • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify C)).rank =
      (fromCols (s • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify Aᵀ) (complexify Cᵀ)).rank := by
  rw [← rank_transpose, transpose_fromRows', transpose_sub, transpose_smul, transpose_one,
    complexify_transpose, complexify_transpose]

end S5

/-! ## From `Structure/Controllability.lean` -/

section S9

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
  -- assembled from the public chapter 13 parts (the bundle is private there)
  (not_controllableOn_iff_exists_left_eigenvector A B hT).trans
    ⟨fun ⟨η, h0, μ, hA, hB⟩ => ⟨η, μ, h0, hA, hB⟩, fun ⟨η, μ, h0, hA, hB⟩ => ⟨η, h0, μ, hA, hB⟩⟩

/-- Helper (gramianInf_unique). -/
private lemma gramianInf_unique (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (hA : IsHurwitz A) (W : Matrix (Fin n) (Fin n) ℝ) (hW : A * W + W * Aᵀ = -(B * Bᵀ)) :
    W = gramianInf A B :=
  -- assembled from the public chapter 13 parts (the bundle is private there)
  eq_gramianInf_of_lyapunov A B hA W hW

/-- Helper (gramianInf_posDef_iff). -/
private lemma gramianInf_posDef_iff (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (hA : IsHurwitz A) :
    (gramianInf A B).PosDef ↔ ∀ T, 0 < T → ControllableOn A B T :=
  -- assembled from the public chapter 13 parts (the bundle is private there)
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
  -- assembled from the public chapter 13 parts (the bundle is private there)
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
  -- assembled from the public chapter 13 parts (the bundle is private there)
  ⟨gramianInf_posDef_iff_exists_gramian_posDef A B hA,
    gramianInf_posDef_iff_forall_gramian_posDef A B hA⟩

/-- `l13:thm:surjective` Controllable on `[0, T]` iff `𝓛_r` is onto `ℝⁿ`; the range of
`𝓛_r` is the set reachable from the origin at time `T`; the set reachable from `x(0)` is
the affine set `e^{AT}x(0) + 𝓡(𝓛_r)`.
DECISION: `𝓡(𝓛_r)` is the image of the admissible inputs under `reachOp`. -/
private theorem controllableOn_iff_reachOp_surjective (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (T : ℝ) (hT : 0 < T) :
    (ControllableOn A B T ↔
      {x : Fin n → ℝ | ∃ u, Admissible T u ∧ reachOp A B T u = x} = Set.univ) ∧
    {x : Fin n → ℝ | ∃ u, Admissible T u ∧ finalState A B T 0 u = x} =
      {x | ∃ u, Admissible T u ∧ reachOp A B T u = x} ∧
    ∀ x₀ : Fin n → ℝ,
      {x : Fin n → ℝ | ∃ u, Admissible T u ∧ finalState A B T x₀ u = x} =
        (fun y => NormedSpace.exp ((T : ℝ) • A) *ᵥ x₀ + y) '' {x | ∃ u, Admissible T u ∧ reachOp A
            B T u = x} :=
  -- assembled from the public chapter 13 parts (the bundle is private there)
  ⟨controllableOn_iff_image_reachOp_eq_univ A B T hT,
    image_finalState_zero_eq_image_reachOp A B T hT,
    image_finalState_eq_exp_mulVec_add_image_reachOp A B T hT⟩

/-- `l13:pro:gramianode` As a function of the final time, `d/dT W_c(0, T) =
A W_c(0, T) + W_c(0, T) Aᵀ + B Bᵀ` for every real `T`, and `W_c(0, 0) = 0`.
DECISION: the derivative is stated entrywise (`HasDerivAt` of each entry), which avoids
choosing a norm on matrices. DECISION: the identity for every real
`T` (it holds at `T = 0` and for `T < 0` as well, not only for `T > 0`). -/
private theorem gramian_hasDerivAt (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    (∀ T : ℝ, ∀ i j : Fin n,
      HasDerivAt (fun S => gramian A B S i j)
        ((A * gramian A B T + gramian A B T * Aᵀ + B * Bᵀ) i j) T) ∧
    gramian A B 0 = 0 :=
  -- assembled from the public chapter 13 parts (the bundle is private there)
  ⟨fun T i j => hasDerivAt_gramian A B T i j, gramian_zero A B⟩

/-- `l13:thm:main` (part: (i)–(v) and the Hurwitz clause) For any `T > 0` the following are
equivalent: (i) controllable on `[0, T]`; (ii) `W_c(0, T)` invertible; (iii)
`rank 𝒞(A, B) = n`; (iv) no left eigenvector `η` of `A` has `ηᵀB = 0`; (v)
`rank [λI - A, B] = n` for every `λ ∈ σ(A)`. When `A` is Hurwitz, each is also equivalent to
positive definiteness of the solution of `AW + WAᵀ = -BBᵀ`. Condition (vi), the
Jordan-form test, is in ControlLib. (Split from one statement so that (i)–(v) can
be proved while (vi) waits; together the two state exactly the approved six-item TFAE.)
DECISION: the Hurwitz clause is stated for every solution `W` of the Lyapunov equation
(it is unique). -/
private theorem controllability_tfae (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (T : ℝ) (hT : 0 < T) :
    List.TFAE [ControllableOn A B T,
      IsUnit (gramian A B T).det,
      (controllabilityMatrix A B).rank = n,
      ¬ ∃ (μ : ℂ) (η : Fin n → ℂ), η ≠ 0 ∧ η ᵥ* complexify A = μ • η ∧ η ᵥ* complexify B = 0,
      ∀ μ ∈ spectrum ℂ (complexify A),
        (fromCols (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify B)).rank = n] ∧
    (IsHurwitz A → ∀ W : Matrix (Fin n) (Fin n) ℝ, A * W + W * Aᵀ = -(B * Bᵀ) →
      (ControllableOn A B T ↔ W.PosDef)) :=
  -- assembled from the public chapter 13 parts (the bundle is private there)
  by
  have e : (¬ ∃ (μ : ℂ) (η : Fin n → ℂ), η ≠ 0 ∧ η ᵥ* complexify A = μ • η ∧
      η ᵥ* complexify B = 0) ↔
      ∀ (μ : ℂ) (η : Fin n → ℂ), η ≠ 0 → η ᵥ* complexify A = μ • η → η ᵥ* complexify B ≠ 0 :=
    ⟨fun h μ η hη hA hB => h ⟨μ, η, hη, hA, hB⟩, fun h ⟨μ, η, hη, hA, hB⟩ => h μ η hη hA hB⟩
  have h := controllableOn_tfae A B T hT
  rw [← e] at h
  exact ⟨h, fun hA W hW => controllableOn_iff_posDef_of_isHurwitz A B T hT hA W hW⟩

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
  -- assembled from the public chapter 13 parts (the bundle is private there)
  ⟨controllableOn_iff_isUnit_det A B hT, reachOp_image_eq A B hT,
    orthogonal_reachOp_image_eq_ker_gramian A B T hT,
    Set.ext fun z => gramian_mulVec_eq_zero_iff A B hT z⟩

end S9

/-! ## From `Structure/Observability.lean` -/

section S10

open Matrix MeasureTheory intervalIntegral Filter Topology ProbabilityTheory
open scoped Matrix
variable {n m p : ℕ}
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `ObservableOn A C T`: the system `ẋ = Ax`, `y = Cx` is observable on `[0, T]`, that is, two
initial states with the same output `Ce^{At}x` for every `t ∈ [0, T]` are equal. It is defined
for every real `T`; the book's `T > 0` is a hypothesis of each theorem (for `T = 0` it says `C`
is injective). ControlLib's `IsObservable` is the algebraic notion (the observability matrix has
trivial null space); for `T > 0` the two agree, through `observableOn_iff_rank` and
`isObservable_iff_observabilityMatrix_rank_eq`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 14.1. -/
@[blueprint "def:observableOn"
  (title := "Observability on an interval")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$ (the rows
    indexed by a finite set) and $T \in \mathbb{R}$. The system $\dot x = Ax$, $y = Cx$ is
    \emph{observable on $[0, T]$} if the initial state is determined by the output
    $y(t) = Ce^{At}x(0)$, $0 \le t \le T$: for all $x, \hat x \in \mathbb{R}^n$,
    \[
    Ce^{At}x = Ce^{At}\hat x \text{ for every } t \in [0, T] \implies x = \hat x .
    \]
    The book takes $T > 0$; here $T$ is any real number and $T > 0$ is a hypothesis of the
    results.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~14.1.
  -/)]
def ObservableOn (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix κ (Fin n) ℝ) (T : ℝ) : Prop :=
  ∀ x x' : Fin n → ℝ,
    (∀ t ∈ Set.Icc 0 T, C *ᵥ (NormedSpace.exp ((t : ℝ) • A) *ᵥ x) = C *ᵥ (NormedSpace.exp ((t : ℝ)
        • A) *ᵥ x')) → x = x'

/-- `obsOp A C x`, the observability operator `𝓛_o`: it maps an initial state `x ∈ ℝⁿ` to the
output signal `t ↦ Ce^{At}x`. The signal is defined for every real `t`; on `[0, T]` it is an
element of the signal space `𝒴_T` of signals continuous on `[0, T]` (`continuous_obsOp`), two
signals being equal in `𝒴_T` when they agree on `[0, T]`. It is linear
(`obsOp_smul_add_smul`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 14.2. -/
@[blueprint "def:obsOp"
  (title := "Observability operator")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $C \in \mathbb{R}^{p\times n}$ (the
    rows indexed by a finite set). The \emph{observability operator} $\mathcal L_o$ of $(A, C)$
    maps $x \in \mathbb{R}^n$ to the signal $\mathcal L_o x : \mathbb{R} \to \mathbb{R}^p$,
    \[
    (\mathcal L_o x)(t) = Ce^{At}x \qquad (t \in \mathbb{R}) .
    \]
    The book defines it on $[0, T]$, with values in the space $\mathcal Y_T$ of continuous
    signals on $[0, T]$ and the inner product
    $\langle y, w\rangle = \int_0^T y(t)^{\mathsf T} w(t)\,dt$; here $\mathcal Y_T$ is the set
    of signals continuous on $[0, T]$, compared on $[0, T]$. The operator is linear
    (\cref{thm:obsOp-smul-add-smul}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~14.2.
  -/)]
noncomputable def obsOp (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix κ (Fin n) ℝ)
    (x : Fin n → ℝ) : ℝ → κ → ℝ :=
  fun t => C *ᵥ (NormedSpace.exp ((t : ℝ) • A) *ᵥ x)

/-- `obsAdj A C T y`, the adjoint `𝓛_o^* y = ∫₀ᵀ e^{Aᵀt}Cᵀy(t) dt` of the observability operator
on `[0, T]`, written `∫₀ᵀ (e^{At})ᵀCᵀy(t) dt`. It is defined on every signal; on a signal whose
integrand is not integrable it takes the junk value of the interval integral, so it is used with
`ContinuousOn y (Set.Icc 0 T)`. That it is the adjoint of `obsOp` is `obsOp_dot`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 14.2. -/
@[blueprint "def:obsAdj"
  (title := "Adjoint of the observability operator")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$ (the rows
    indexed by a finite set) and $T \in \mathbb{R}$. The \emph{adjoint of the observability
    operator} $\mathcal L_o$ (\cref{def:obsOp}) on $[0, T]$ maps a signal
    $y : \mathbb{R} \to \mathbb{R}^p$ to
    \[
    \mathcal L_o^* y = \int_0^T \bigl(e^{At}\bigr)^{\mathsf T} C^{\mathsf T} y(t)\,dt
    = \int_0^T e^{A^{\mathsf T} t} C^{\mathsf T} y(t)\,dt \in \mathbb{R}^n ,
    \]
    the integral being taken to be $0$ when the integrand is not integrable. For $y$ continuous
    on $[0, T]$ it satisfies $\int_0^T (\mathcal L_o x)(t)^{\mathsf T} y(t)\,dt
    = x^{\mathsf T}\mathcal L_o^* y$ (\cref{thm:obsOp-dot}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~14.2.
  -/)]
noncomputable def obsAdj (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix κ (Fin n) ℝ)
    (T : ℝ) (y : ℝ → κ → ℝ) : Fin n → ℝ :=
  ∫ t in (0)..T, (NormedSpace.exp ((t : ℝ) • A))ᵀ *ᵥ (Cᵀ *ᵥ y t)

/-- `obsGramian A C T`, the observability Gramian `W_o(0, T) = ∫₀ᵀ e^{Aᵀt}CᵀCe^{At} dt`, written
`∫₀ᵀ (e^{At})ᵀCᵀCe^{At} dt` and integrated entry by entry, for every real `T` (oriented
integral). This is the first form in the book's definition; `obsGramian_eq_shifted` gives the
second. By duality it is the controllability Gramian of `(Aᵀ, Cᵀ)` (`obsGramian_eq_gramian`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 14.3. -/
@[blueprint "def:obsGramian"
  (title := "Observability Gramian")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$ (the rows
    indexed by a finite set) and $T \in \mathbb{R}$. The \emph{observability Gramian} of
    $(A, C)$ on $[0, T]$ is the $n\times n$ matrix
    \[
    W_o(0, T) = \int_0^T \bigl(e^{At}\bigr)^{\mathsf T} C^{\mathsf T} C e^{At}\,dt
    = \int_0^T e^{A^{\mathsf T} t} C^{\mathsf T} C e^{At}\,dt ,
    \]
    integrated entry by entry, the integral being oriented for $T < 0$. The book's second form
    $\int_0^T e^{A^{\mathsf T}(T-\tau)}C^{\mathsf T} Ce^{A(T-\tau)}\,d\tau$ is
    \cref{thm:obsGramian-eq-shifted}.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~14.3.
  -/)]
noncomputable def obsGramian (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix κ (Fin n) ℝ)
    (T : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∫ t in (0)..T, ((NormedSpace.exp ((t : ℝ) • A))ᵀ * Cᵀ * C * NormedSpace.exp
      ((t : ℝ) • A)) i j

/-- The infinite-horizon observability Gramian `W_{o,∞} = ∫₀^∞ e^{Aᵀt}CᵀCe^{At} dt`, written
`∫₀^∞ (e^{At})ᵀCᵀCe^{At} dt`, the integral taken entry by entry over `(0, ∞)`. An entry whose
integrand is not integrable gets the junk value `0`; when `A` is Hurwitz every entry converges
and `W_{o,∞}` is the limit of `W_o(0, T)` as `T → ∞` (`obsGramian_tendsto_obsGramianInf`). It
is the chapter 10 Lyapunov integral `∫₀^∞ e^{Aᵀt}Qe^{At} dt` with `Q = CᵀC`, and by duality the
infinite-horizon controllability Gramian of `(Aᵀ, Cᵀ)` (`obsGramianInf_eq_gramianInf`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 14.4. -/
@[blueprint "def:obsGramianInf"
  (title := "Infinite-horizon observability Gramian")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and let $C$ be a real matrix with $n$
    columns (its rows indexed by any finite set). The \emph{infinite-horizon observability
    Gramian} of $(A, C)$ is
    \[
    W_{o,\infty} = \int_0^\infty \bigl(e^{At}\bigr)^{\mathsf T} C^{\mathsf T} C e^{At}\,dt
    = \int_0^\infty e^{A^{\mathsf T} t} C^{\mathsf T} C e^{At}\,dt \in \mathbb{R}^{n\times n},
    \]
    the integral taken entry by entry over $(0, \infty)$ as a Lebesgue integral; an entry whose
    integrand is not integrable is set to $0$. When $A$ is Hurwitz every entry converges and
    $W_{o,\infty} = \lim_{T\to\infty} W_o(0, T)$ (\cref{thm:obsGramian-tendsto-obsGramianInf}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~14.4.
  -/)]
noncomputable def obsGramianInf (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix κ (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∫ t in Set.Ioi 0, ((NormedSpace.exp ((t : ℝ) • A))ᵀ * Cᵀ * C *
      NormedSpace.exp ((t : ℝ) • A)) i j

/-- The `N`-step observability matrix `𝒪_N = [C; CA; …; CA^{N-1}]`: its row `(k, i)`, for
`k < N`, is row `i` of `CAᵏ`. For `N = n` it is `observabilityMatrix A C` (definitionally).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 14.11. -/
@[blueprint "def:obsMatrixN"
  (title := "N-step observability matrix")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, let $C$ be a real matrix with $n$
    columns and $p$ rows (indexed by any finite set), and let $N \in \mathbb{N}$. The
    \emph{$N$-step observability matrix} is the $Np \times n$ block matrix
    \[
    \mathcal{O}_N = \begin{bmatrix} C \\ CA \\ \vdots \\ CA^{N-1} \end{bmatrix},
    \]
    whose row $(k, i)$, $k < N$, is the $i$-th row of $CA^k$. For $N = n$ it is the
    observability matrix $\mathcal{O}(A, C)$ (\cref{def:observabilityMatrix}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~14.11.
  -/)]
def obsMatrixN (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix κ (Fin n) ℝ) (N : ℕ) :
    Matrix (Fin N × κ) (Fin n) ℝ :=
  Matrix.of fun q j => (C * A ^ (q.1 : ℕ)) q.2 j

/-- `ObservableIn A C N`: the discrete-time system `x(t+1) = Ax(t)`, `y(t) = Cx(t)` is
observable in `N` steps, that is, `x(0)` is determined by the samples `y(0), …, y(N-1)`, where
`y(t) = CAᵗx(0)`: two initial states with the same first `N` samples are equal. ControlLib's
algebraic `IsObservable A C` is the case `N = n` (up to linearity).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 14.6. -/
@[blueprint "def:observableIn"
  (title := "Observability in N steps")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$ (the rows
    indexed by a finite set) and $N \in \mathbb{N}$. The system $x(t+1) = Ax(t)$,
    $y(t) = Cx(t)$ is \emph{observable in $N$ steps} if $x(0)$ is determined by
    $y(0), \dots, y(N-1)$, where $y(t) = CA^tx(0)$: for all $x, \hat x \in \mathbb{R}^n$,
    \[
    CA^tx = CA^t\hat x \text{ for every } t < N \implies x = \hat x .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~14.6.
  -/)]
def ObservableIn (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix κ (Fin n) ℝ) (N : ℕ) : Prop :=
  ∀ x x' : Fin n → ℝ, (∀ t < N, C *ᵥ (A ^ t *ᵥ x) = C *ᵥ (A ^ t *ᵥ x')) → x = x'

/-- `ReconstructibleIn A C N`: the discrete-time system `x(t+1) = Ax(t)`, `y(t) = Cx(t)` is
reconstructible in `N` steps, that is, the state `x(N) = Aᴺx(0)` is determined by the samples
`y(0), …, y(N-1)`: two initial states with the same first `N` samples have the same `Aᴺx(0)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 14.6. -/
@[blueprint "def:reconstructibleIn"
  (title := "Reconstructibility in N steps")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$ (the rows
    indexed by a finite set) and $N \in \mathbb{N}$. The system $x(t+1) = Ax(t)$,
    $y(t) = Cx(t)$ is \emph{reconstructible in $N$ steps} if $x(N) = A^Nx(0)$ is determined by
    $y(0), \dots, y(N-1)$, where $y(t) = CA^tx(0)$: for all $x, \hat x \in \mathbb{R}^n$,
    \[
    CA^tx = CA^t\hat x \text{ for every } t < N \implies A^Nx = A^N\hat x .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~14.6.
  -/)]
def ReconstructibleIn (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix κ (Fin n) ℝ) (N : ℕ) :
    Prop :=
  ∀ x x' : Fin n → ℝ, (∀ t < N, C *ᵥ (A ^ t *ᵥ x) = C *ᵥ (A ^ t *ᵥ x')) →
    A ^ N *ᵥ x = A ^ N *ᵥ x'

/-- Duality of the Gramians: the observability Gramian `W_o(0, T)` of `(A, C)` is the
controllability Gramian of the dual pair `(Aᵀ, Cᵀ)`, for every real `T`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 14.12. -/
@[blueprint "thm:obsGramian-eq-gramian"
  (title := "Duality: the observability and controllability Gramians")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$ and
    $T \in \mathbb{R}$. The observability Gramian of $(A, C)$ on $[0, T]$
    (\cref{def:obsGramian}) is the controllability Gramian of $(A^{\mathsf T}, C^{\mathsf T})$
    on $[0, T]$ (\cref{def:gramian}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~14.12(ii).
  -/)
  (proof := /-- The controllability Gramian of $(A^{\mathsf T}, C^{\mathsf T})$ is
    $\int_0^T e^{A^{\mathsf T} t}C^{\mathsf T}(C^{\mathsf T})^{\mathsf T}
    (e^{A^{\mathsf T} t})^{\mathsf T}\,dt$, and
    $e^{A^{\mathsf T} t} = (e^{At})^{\mathsf T}$, so the integrands agree entry by entry. -/)]
lemma obsGramian_eq_gramian (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (T : ℝ) : obsGramian A C T = gramian Aᵀ Cᵀ T := by
  ext i j
  simp only [obsGramian, gramian, of_apply, expm_transpose, transpose_transpose]

/-- Duality: for `T > 0`, `ẋ = Ax`, `y = Cx` is observable on `[0, T]` iff the dual system
`ẋ = Aᵀx + Cᵀu` is controllable on `[0, T]`. ControlLib's algebraic counterpart is
`isControllable_iff_isObservable_transpose`, stated over `ℂ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 14.12. -/
@[blueprint "thm:observableOn-iff-controllableOn"
  (title := "Duality: observability and controllability")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$ and
    $T > 0$. The system $\dot x = Ax$, $y = Cx$ is observable on $[0, T]$
    (\cref{def:observableOn}) if and only if $(A^{\mathsf T}, C^{\mathsf T})$ is controllable on
    $[0, T]$ (\cref{def:controllableOn}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~14.12(iv).
  -/)
  (proof := /-- Controllability of $(A^{\mathsf T}, C^{\mathsf T})$ on $[0, T]$ is invertibility of
    its Gramian (\cref{thm:controllableOn-iff-isUnit-det}), which is $W_o(0, T)$
    (\cref{thm:obsGramian-eq-gramian}); its null space is
    $\{z : z^{\mathsf T} e^{A^{\mathsf T} t}C^{\mathsf T} = 0 \text{ on } [0, T]\}
    = \{z : Ce^{At}z = 0 \text{ on } [0, T]\}$ (\cref{thm:gramian-mulVec-eq-zero-iff}). So it is
    trivial if and only if two initial states with the same output on $[0, T]$ are equal: apply
    it to their difference. -/)]
lemma observableOn_iff_controllableOn (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) {T : ℝ} (hT : 0 < T) :
    ObservableOn A C T ↔ ControllableOn Aᵀ Cᵀ T := by
  obtain ⟨h1, -, -, h4⟩ := gramian_test_parts Aᵀ Cᵀ T hT
  rw [h1, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  have key : ∀ z, gramian Aᵀ Cᵀ T *ᵥ z = 0 ↔ ∀ t ∈ Set.Icc 0 T, C *ᵥ (NormedSpace.exp ((t : ℝ) • A)
      *ᵥ z) = 0 := by
    intro z
    have := congrArg (z ∈ ·) h4
    simpa [vecMul_expm_transpose] using this
  constructor
  · intro h x y hxy
    have h0 := (key (x - y)).1 (by rw [mulVec_sub, hxy, sub_self])
    exact h x y fun t ht => by
      have := h0 t ht
      rwa [mulVec_sub, mulVec_sub, sub_eq_zero] at this
  · intro h x y hxy
    apply h
    rw [← sub_eq_zero, ← mulVec_sub]
    exact (key _).2 fun t ht => by rw [mulVec_sub, mulVec_sub, hxy t ht, sub_self]

/-- The output `𝓛_o x = (t ↦ Ce^{At}x)` of the observability operator is continuous, so in
particular it lies in the signal space `𝒴_T` of signals continuous on `[0, T]`, for every `T`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 14.2. -/
@[blueprint "thm:continuous-obsOp"
  (title := "The observability operator maps into the continuous signals")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$ and
    $x \in \mathbb{R}^n$. Then the signal $t \mapsto (\mathcal L_o x)(t) = Ce^{At}x$
    (\cref{def:obsOp}) is continuous on $\mathbb{R}$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~14.2.
  -/)
  (proof := /-- $t \mapsto e^{At}$ is continuous, and multiplying by the constants $C$ and $x$
    preserves continuity. -/)]
lemma continuous_obsOp (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (x : Fin n → ℝ) : Continuous (obsOp A C x) :=
  continuous_const.matrix_mulVec ((continuous_expm A).matrix_mulVec continuous_const)

/-- The adjoint identity: for `T ≥ 0`, `x ∈ ℝⁿ` and `y` continuous on `[0, T]`,
`∫₀ᵀ (𝓛_o x)(t)ᵀy(t) dt = xᵀ𝓛_o^* y`, so `obsAdj` is the adjoint of `obsOp` for the inner
product of `𝒴_T`. George's `obsAdj_adjoint` states it for `T > 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 14.2. -/
@[blueprint "thm:obsOp-dot"
  (title := "The adjoint identity of the observability operator")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$ and
    $T \ge 0$, let $x \in \mathbb{R}^n$, and let $y : \mathbb{R} \to \mathbb{R}^p$ be continuous
    on $[0, T]$. Then (\cref{def:obsOp}, \cref{def:obsAdj})
    \[
    \int_0^T (\mathcal L_o x)(t)^{\mathsf T} y(t)\,dt = x^{\mathsf T}\,\mathcal L_o^* y .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~14.2.
  -/)
  (proof := /-- $(Ce^{At}x)^{\mathsf T} y(t) = x^{\mathsf T}(e^{At})^{\mathsf T} C^{\mathsf T}
    y(t)$. The integrand $t \mapsto (e^{At})^{\mathsf T} C^{\mathsf T} y(t)$ is continuous on
    $[0, T]$, hence integrable, and the constant row vector $x^{\mathsf T}$ comes out of the
    integral. -/)]
lemma obsOp_dot (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) {T : ℝ}
    (hT : 0 ≤ T) (x : Fin n → ℝ) {y : ℝ → Fin p → ℝ} (hy : ContinuousOn y (Set.Icc 0 T)) :
    ∫ t in (0)..T, obsOp A C x t ⬝ᵥ y t = x ⬝ᵥ obsAdj A C T y := by
  let L : (Fin n → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun v => x ⬝ᵥ v
      map_add' := dotProduct_add x
      map_smul' := fun c v => dotProduct_smul c x v }
  have hg : ContinuousOn (fun t => (NormedSpace.exp ((t : ℝ) • A))ᵀ *ᵥ (Cᵀ *ᵥ y t)) (Set.Icc 0 T) :=
    continuousOn_mulVec (continuous_expm A).matrix_transpose.continuousOn
      (continuousOn_mulVec continuousOn_const hy)
  rw [obsAdj, ← show (∫ t in (0)..T, x ⬝ᵥ ((NormedSpace.exp ((t : ℝ) • A))ᵀ *ᵥ (Cᵀ *ᵥ y t))) =
      x ⬝ᵥ ∫ t in (0)..T, (NormedSpace.exp ((t : ℝ) • A))ᵀ *ᵥ (Cᵀ *ᵥ y t) from
    L.intervalIntegral_comp_comm (hg.intervalIntegrable_of_Icc hT)]
  congr 1; ext t
  simp only [obsOp]
  rw [dotProduct_mulVec, vecMul_transpose, dotProduct_mulVec, vecMul_transpose]

/-- `𝓛_o^*𝓛_o x = W_o(0, T)x` for every `x` and every real `T`: the composition of the
observability operator and its adjoint is multiplication by the observability Gramian.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 14.2. -/
@[blueprint "thm:obsAdj-obsOp"
  (title := "The observability Gramian as the operator product")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$,
    $T \in \mathbb{R}$ and $x \in \mathbb{R}^n$. Then (\cref{def:obsOp}, \cref{def:obsAdj},
    \cref{def:obsGramian})
    \[
    \mathcal L_o^*(\mathcal L_o x) = W_o(0, T)\,x
    = \Bigl(\int_0^T e^{A^{\mathsf T} t} C^{\mathsf T} C e^{At}\,dt\Bigr) x .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~14.2.
  -/)
  (proof := /-- $\mathcal L_o^*(\mathcal L_o x) = \int_0^T (e^{At})^{\mathsf T} C^{\mathsf T}
    Ce^{At}x\,dt$. The matrix integrand is continuous, so the integral of the matrix applied to
    the constant vector $x$ is the matrix integral applied to $x$. -/)]
lemma obsAdj_obsOp (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (T : ℝ)
    (x : Fin n → ℝ) : obsAdj A C T (obsOp A C x) = obsGramian A C T *ᵥ x := by
  rw [obsGramian, matrix_intervalIntegral_mulVec]
  · simp only [obsAdj, obsOp, mulVec_mulVec, Matrix.mul_assoc]
  · exact (((continuous_expm A).matrix_transpose.matrix_mul continuous_const).matrix_mul
      continuous_const).matrix_mul (continuous_expm A)

/-- Helper (no book label): `W_o(0, T)` is symmetric. -/
lemma obsGramian_transpose (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (T : ℝ) : (obsGramian A C T)ᵀ = obsGramian A C T := by
  rw [obsGramian_eq_gramian, gramian_transpose]

/-- For `T > 0`, `W_o(0, T)x = 0` iff `Ce^{At}x = 0` for every `t ∈ [0, T]`: the null space of
the observability Gramian is the set of initial states with zero output on `[0, T]`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 14.2. -/
@[blueprint "thm:obsGramian-mulVec-eq-zero-iff"
  (title := "Gramian test: the null space")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$, $T > 0$
    and $x \in \mathbb{R}^n$. Then $W_o(0, T)x = 0$ (\cref{def:obsGramian}) if and only if
    \[
    Ce^{At}x = 0 \qquad \text{for every } t \in [0, T] .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~14.2.
  -/)
  (proof := /-- $W_o(0, T)$ is the controllability Gramian of $(A^{\mathsf T}, C^{\mathsf T})$
    (\cref{thm:obsGramian-eq-gramian}), and $x^{\mathsf T} e^{A^{\mathsf T} t}C^{\mathsf T}$ is
    $Ce^{At}x$ read as a row. Conclude with the null space of the controllability Gramian
    (\cref{thm:gramian-mulVec-eq-zero-iff}). -/)]
lemma obsGramian_mulVec_eq_zero_iff (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) {T : ℝ} (hT : 0 < T) (x : Fin n → ℝ) :
    obsGramian A C T *ᵥ x = 0 ↔ ∀ t ∈ Set.Icc 0 T, C *ᵥ (NormedSpace.exp ((t : ℝ) • A) *ᵥ x) = 0 :=
        by
  have := congrArg (x ∈ ·) (gramian_test_parts Aᵀ Cᵀ T hT).2.2.2
  simpa [obsGramian_eq_gramian, vecMul_expm_transpose] using this

/-- For `T > 0`, the null space `𝓝(𝓛_o)` of the observability operator (the initial states with
zero output on `[0, T]`) is the null space of the observability Gramian `W_o(0, T)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 14.2. -/
@[blueprint "thm:obsNull-eq-ker"
  (title := "Gramian test: the unobservable subspace")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$ and
    $T > 0$. Then (\cref{def:obsOp}, \cref{def:obsGramian})
    \[
    \mathcal N(\mathcal L_o) = \{\, x \in \mathbb{R}^n : (\mathcal L_o x)(t) = 0
    \text{ for every } t \in [0, T] \,\} = \mathcal N\bigl(W_o(0, T)\bigr) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~14.2.
  -/)
  (proof := /-- $(\mathcal L_o x)(t) = Ce^{At}x$, so this is
    \cref{thm:obsGramian-mulVec-eq-zero-iff} for each $x$. -/)]
lemma obsNull_eq_ker (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) {T : ℝ}
    (hT : 0 < T) :
    {x : Fin n → ℝ | ∀ t ∈ Set.Icc 0 T, obsOp A C x t = 0} =
      (LinearMap.ker (obsGramian A C T).mulVecLin : Set (Fin n → ℝ)) := by
  ext x
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe, LinearMap.mem_ker, mulVecLin_apply,
    obsGramian_mulVec_eq_zero_iff A C hT, obsOp]

/-- The range of the observability Gramian is the orthogonal complement (for the dot product) of
its null space, `𝓡(W_o(0, T)) = 𝓝(W_o(0, T))^⊥`, for every real `T`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 14.2. -/
@[blueprint "thm:obsGramian-range-eq-orth"
  (title := "Gramian test: the range")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$ and
    $T \in \mathbb{R}$, and let $W = W_o(0, T)$ (\cref{def:obsGramian}). Then
    \[
    \mathcal R(W) = \{\, z \in \mathbb{R}^n : x^{\mathsf T} z = 0
    \text{ for every } x \in \mathcal N(W) \,\} = \mathcal N(W)^\perp .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~14.2.
  -/)
  (proof := /-- $W$ is symmetric. If $z = Ww$ and $Wx = 0$ then
    $x^{\mathsf T} Ww = (Wx)^{\mathsf T} w = 0$. Conversely a vector orthogonal to
    $\mathcal N(W^{\mathsf T}) = \mathcal N(W)$ lies in $\mathcal R(W)$. -/)]
lemma obsGramian_range_eq_orth (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (T : ℝ) :
    (LinearMap.range (obsGramian A C T).mulVecLin : Set (Fin n → ℝ)) =
      {z | ∀ x ∈ (LinearMap.ker (obsGramian A C T).mulVecLin : Set (Fin n → ℝ)),
        x ⬝ᵥ z = 0} := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩ x hx
    simp only [SetLike.mem_coe, LinearMap.mem_ker, mulVecLin_apply] at hx
    rw [mulVecLin_apply, dotProduct_mulVec, ← mulVec_transpose, obsGramian_transpose, hx,
      zero_dotProduct]
  · intro h
    refine mem_range_of_orth_ker _ z fun w hw => ?_
    rw [obsGramian_transpose] at hw
    rw [dotProduct_comm]
    exact h w (by simpa using hw)

/-- For `T > 0`, the range `𝓡(𝓛_o^*)` of the adjoint of the observability operator on the signals
continuous on `[0, T]` is the range of the observability Gramian `W_o(0, T)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 14.2. -/
@[blueprint "thm:obsAdj-image-eq"
  (title := "Gramian test: the range of the adjoint")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$ and
    $T > 0$. Then (\cref{def:obsAdj}, \cref{def:obsGramian})
    \[
    \{\, \mathcal L_o^* y : y : \mathbb{R} \to \mathbb{R}^p \text{ continuous on } [0, T] \,\}
    = \mathcal R\bigl(W_o(0, T)\bigr) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~14.2.
  -/)
  (proof := /-- For $z = W_o(0, T)w$ take $y = \mathcal L_o w$, continuous
    (\cref{thm:continuous-obsOp}), with $\mathcal L_o^* y = W_o(0, T)w$
    (\cref{thm:obsAdj-obsOp}). Conversely, $\mathcal R(W_o(0, T))$ is the orthogonal complement
    of $\mathcal N(W_o(0, T)) = \mathcal N(\mathcal L_o)$ (\cref{thm:obsGramian-range-eq-orth},
    \cref{thm:obsNull-eq-ker}), and for $x \in \mathcal N(\mathcal L_o)$,
    $x^{\mathsf T}\mathcal L_o^* y = \int_0^T (\mathcal L_o x)(t)^{\mathsf T} y(t)\,dt = 0$
    (\cref{thm:obsOp-dot}). -/)]
lemma obsAdj_image_eq (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) {T : ℝ}
    (hT : 0 < T) :
    {v : Fin n → ℝ | ∃ y : ℝ → Fin p → ℝ, ContinuousOn y (Set.Icc 0 T) ∧ obsAdj A C T y = v} =
      (LinearMap.range (obsGramian A C T).mulVecLin : Set (Fin n → ℝ)) := by
  ext v
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [obsGramian_range_eq_orth]
    intro x hx
    rw [← obsNull_eq_ker A C hT] at hx
    simp only [Set.mem_ofPred_eq] at hx
    rw [← obsOp_dot A C hT.le x hy,
      intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)), intervalIntegral.integral_zero]
    intro t ht
    rw [Set.uIcc_of_le hT.le] at ht
    simp [hx t ht]
  · rintro ⟨z, rfl⟩
    exact ⟨obsOp A C z, (continuous_obsOp A C z).continuousOn, obsAdj_obsOp A C T z⟩

/-- For `T > 0`, `ẋ = Ax`, `y = Cx` is observable on `[0, T]` iff the observability Gramian
`W_o(0, T)` is invertible.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 14.2. -/
@[blueprint "thm:observableOn-iff-isUnit-obsGramian"
  (title := "Gramian test: invertibility")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$ and
    $T > 0$. The system $\dot x = Ax$, $y = Cx$ is observable on $[0, T]$
    (\cref{def:observableOn}) if and only if $W_o(0, T)$ (\cref{def:obsGramian}) is invertible,
    $\det W_o(0, T) \ne 0$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~14.2.
  -/)
  (proof := /-- $(A, C)$ is observable on $[0, T]$ if and only if $(A^{\mathsf T}, C^{\mathsf T})$
    is controllable on $[0, T]$ (\cref{thm:observableOn-iff-controllableOn}), which holds if and
    only if the controllability Gramian of $(A^{\mathsf T}, C^{\mathsf T})$ is invertible
    (\cref{thm:controllableOn-iff-isUnit-det}); that Gramian is $W_o(0, T)$
    (\cref{thm:obsGramian-eq-gramian}). -/)]
lemma observableOn_iff_isUnit_obsGramian (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) {T : ℝ} (hT : 0 < T) :
    ObservableOn A C T ↔ IsUnit (obsGramian A C T).det := by
  rw [observableOn_iff_controllableOn A C hT, (gramian_test_parts Aᵀ Cᵀ T hT).1,
    obsGramian_eq_gramian]

/-- Duality of the matrices: the transpose of the observability matrix `𝒪(A, C)` is the
controllability matrix `𝒞(Aᵀ, Cᵀ)` of the dual pair. ControlLib's
`controllabilityMatrix_transpose` is the other orientation, stated over `ℂ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 14.12. -/
@[blueprint "thm:obsMatrix-transpose"
  (title := "Duality: the observability and controllability matrices")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $C \in \mathbb{R}^{p\times n}$. Then
    (\cref{def:observabilityMatrix}, \cref{def:controllabilityMatrix})
    \[
    \mathcal{O}(A, C)^{\mathsf T} = \mathcal{C}(A^{\mathsf T}, C^{\mathsf T}) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~14.12(i).
  -/)
  (proof := /-- Transposing the block column $\mathcal{O}(A, C)$ block by block gives the block
    row $\begin{bmatrix}C^{\mathsf T} & (CA)^{\mathsf T} & \cdots &
    (CA^{n-1})^{\mathsf T}\end{bmatrix}$, and
    $(CA^k)^{\mathsf T} = (A^{\mathsf T})^kC^{\mathsf T}$. -/)]
lemma obsMatrix_transpose (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    (observabilityMatrix A C)ᵀ = controllabilityMatrix Aᵀ Cᵀ := by
  ext i q
  simp only [transpose_apply, observabilityMatrix, controllabilityMatrix, of_apply, ←
      transpose_pow, ← transpose_mul]

/-- Kalman rank test: for `T > 0`, `ẋ = Ax`, `y = Cx` is observable on `[0, T]` iff the
observability matrix `𝒪(A, C) = [C; CA; …; CA^{n-1}]` has rank `n`. ControlLib's
`isObservable_iff_observabilityMatrix_rank_eq` is the same rank condition for the algebraic
`IsObservable`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 14.6. -/
@[blueprint "thm:observableOn-iff-rank"
  (title := "Kalman rank test for observability")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$ and
    $T > 0$. The system $\dot x = Ax$, $y = Cx$ is observable on $[0, T]$
    (\cref{def:observableOn}) if and only if
    \[
    \operatorname{rank}\begin{bmatrix} C \\ CA \\ \vdots \\ CA^{n-1} \end{bmatrix} = n ,
    \]
    the matrix being the observability matrix $\mathcal O(A, C)$
    (\cref{def:observabilityMatrix}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~14.6.
  -/)
  (proof := /-- $(A, C)$ is observable on $[0, T]$ if and only if $(A^{\mathsf T}, C^{\mathsf T})$
    is controllable on $[0, T]$ (\cref{thm:observableOn-iff-controllableOn}), which by the
    Kalman rank test for controllability (\cref{thm:controllableOn-iff-rank-ctrb}) holds if and
    only if $\operatorname{rank}\mathcal C(A^{\mathsf T}, C^{\mathsf T}) = n$. Since
    $\mathcal C(A^{\mathsf T}, C^{\mathsf T}) = \mathcal O(A, C)^{\mathsf T}$
    (\cref{thm:obsMatrix-transpose}) and a matrix and its transpose have the same rank, this is
    $\operatorname{rank}\mathcal O(A, C) = n$. -/)]
lemma observableOn_iff_rank (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    {T : ℝ} (hT : 0 < T) : ObservableOn A C T ↔ (observabilityMatrix A C).rank = n := by
  rw [observableOn_iff_controllableOn A C hT, controllableOn_iff_rank_ctrb _ _ hT,
    ← obsMatrix_transpose, rank_transpose]

/-- Helper (no book label): `xᵀ(Aᵀ)ᵏCᵀ` is `CAᵏx` read as a row vector. -/
lemma vecMul_pow_transpose (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (k : ℕ) (x : Fin n → ℝ) : x ᵥ* (Aᵀ ^ k * Cᵀ) = C *ᵥ (A ^ k *ᵥ x) := by
  rw [← transpose_pow, ← transpose_mul, vecMul_transpose, mulVec_mulVec]

/-- Helper (no book label, l14:thm:kalman): `𝒪x = 0` iff `CAᵏx = 0` for every `k`. -/
lemma obsMatrix_mulVec_eq_zero_iff (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (x : Fin n → ℝ) :
    observabilityMatrix A C *ᵥ x = 0 ↔ ∀ k : ℕ, C *ᵥ (A ^ k *ᵥ x) = 0 := by
  rw [← vecMul_transpose, obsMatrix_transpose, vecMul_ctrbMatrix_eq_zero_iff]
  simp only [vecMul_pow_transpose]

/-- Helper (no book label, l14:thm:kalman): for `T > 0`, `Ce^{At}x = 0` on `[0, T]` iff
`CAᵏx = 0` for every `k`. -/
lemma obs_expm_iff_pow (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) {T : ℝ}
    (hT : 0 < T) (x : Fin n → ℝ) :
    (∀ t ∈ Set.Icc 0 T, C *ᵥ (NormedSpace.exp ((t : ℝ) • A) *ᵥ x) = 0) ↔ ∀ k : ℕ, C *ᵥ (A ^ k *ᵥ x)
        = 0 := by
  simp only [← vecMul_expm_transpose, ← vecMul_pow_transpose]
  exact ⟨vecMul_pow_eq_zero _ _ x hT, fun h t _ => vecMul_expm_eq_zero _ _ x h t⟩

/-- Helper (no book label, l14:thm:infinite): `W_{o,∞}(A, C) = W_{c,∞}(Aᵀ, Cᵀ)`. -/
lemma obsGramianInf_eq_gramianInf (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) : obsGramianInf A C = gramianInf Aᵀ Cᵀ := by
  ext i j
  simp only [obsGramianInf, gramianInf, of_apply, expm_transpose, transpose_transpose]

/-- Helper (no book label): the free discrete-time response is `x(t) = Aᵗx(0)`. -/
lemma dtState_free (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (t : ℕ) :
    dtState A (0 : Matrix (Fin n) (Fin 1) ℝ) x (fun _ => 0) t = A ^ t *ᵥ x := by
  induction t with
  | zero => simp [dtState]
  | succ t ih => rw [dtState, ih, zero_mulVec, add_zero, mulVec_mulVec, ← pow_succ']

/-- Helper (no book label, l14:thm:dt): row `(k, i)` of `𝒪_N x` is `(CAᵏx)ᵢ`. -/
lemma obsMatrixN_mulVec_apply (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (N : ℕ) (x : Fin n → ℝ) (k : Fin N) (i : Fin p) :
    (obsMatrixN A C N *ᵥ x) (k, i) = (C *ᵥ (A ^ (k : ℕ) *ᵥ x)) i := by
  rw [mulVec_mulVec]
  rfl

/-- Helper (no book label, l14:thm:dt): `𝒪_N x = 0` iff `CAᵏx = 0` for `k < N`. -/
lemma obsMatrixN_mulVec_eq_zero_iff (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (N : ℕ) (x : Fin n → ℝ) :
    obsMatrixN A C N *ᵥ x = 0 ↔ ∀ k < N, C *ᵥ (A ^ k *ᵥ x) = 0 := by
  constructor
  · intro h k hk
    ext i
    have := congrFun h (⟨k, hk⟩, i)
    rwa [obsMatrixN_mulVec_apply] at this
  · intro h
    ext ⟨k, i⟩
    rw [obsMatrixN_mulVec_apply, h k k.isLt]
    rfl

/-- Helper (no book label, l14:thm:dt): observable in `N` steps iff `𝓝(𝒪_N) = 0`. -/
lemma observableIn_iff_ker (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (N : ℕ) : ObservableIn A C N ↔ ∀ x, obsMatrixN A C N *ᵥ x = 0 → x = 0 := by
  simp only [obsMatrixN_mulVec_eq_zero_iff]
  constructor
  · intro h x hx
    exact h x 0 fun t ht => by rw [hx t ht]; simp
  · intro h x x' hx
    rw [← sub_eq_zero]
    exact h _ fun t ht => by rw [mulVec_sub, mulVec_sub, hx t ht, sub_self]

/-- `l14:pro:knowninput` With a recorded input `u` on `[0, T]`, the signal
`ŷ(t) = y(t) - ∫₀ᵗ Ce^{A(t-τ)}Bu(τ) dτ - Du(t)` is the zero-input response `Ce^{At}x(0)`;
consequently `x(0)` is determined by `(u, y)` on `[0, T]` iff it is determined by the
zero-input response of `ẋ = Ax`, `y = Cx`.
DECISION: the output `y` is `forcedOutput` (variation of constants). DECISION: "`ŷ`
is computable from the record without knowledge of `x(0)`" is the displayed formula, which uses
only `u` and `y`. DECISION: "`x(0)` can be determined" is injectivity of `x(0) ↦` record on
`[0, T]`; for the zero-input response this is `ObservableOn`. The recorded input is
`Admissible T u` (approved input class). -/
private theorem knownInput (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ) (T : ℝ) (hT : 0 < T)
    (u : ℝ → Fin m → ℝ) (hu : Admissible T u) :
    (∀ x₀ : Fin n → ℝ, ∀ t ∈ Set.Icc 0 T,
      forcedOutput A B C D x₀ u t - (∫ τ in (0)..t, C *ᵥ (NormedSpace.exp (((t - τ) : ℝ) • A) *ᵥ (B
          *ᵥ u τ)))
        - D *ᵥ u t = C *ᵥ (NormedSpace.exp ((t : ℝ) • A) *ᵥ x₀)) ∧
    ((∀ x₀ x₀' : Fin n → ℝ,
        (∀ t ∈ Set.Icc 0 T, forcedOutput A B C D x₀ u t = forcedOutput A B C D x₀' u t) →
          x₀ = x₀') ↔ ObservableOn A C T) := by
  have _ := hT -- `0 < T` is not needed
  have key : ∀ x₀ : Fin n → ℝ, ∀ t ∈ Set.Icc 0 T,
      forcedOutput A B C D x₀ u t - (∫ τ in (0)..t, C *ᵥ (NormedSpace.exp (((t - τ) : ℝ) • A) *ᵥ (B
          *ᵥ u τ)))
        - D *ᵥ u t = C *ᵥ (NormedSpace.exp ((t : ℝ) • A) *ᵥ x₀) := by
    intro x₀ t ht
    have hut : Admissible t u :=
      hu.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht.2) le_rfl)
    have hint : IntervalIntegrable (fun τ => NormedSpace.exp (((t - τ) : ℝ) • A) *ᵥ (B *ᵥ u τ))
        volume 0 t := by
      simpa only [mulVec_mulVec] using reachOp_integrable A B ht.1 hut
    have hcomm : (∫ τ in (0)..t, C *ᵥ (NormedSpace.exp (((t - τ) : ℝ) • A) *ᵥ (B *ᵥ u τ))) =
        C *ᵥ ∫ τ in (0)..t, NormedSpace.exp (((t - τ) : ℝ) • A) *ᵥ (B *ᵥ u τ) :=
      (LinearMap.toContinuousLinearMap C.mulVecLin).intervalIntegral_comp_comm hint
    rw [hcomm, forcedOutput, finalState, mulVec_add]
    abel
  refine ⟨key, ?_⟩
  have hfo : ∀ x₀ x₀' : Fin n → ℝ, ∀ t ∈ Set.Icc 0 T,
      forcedOutput A B C D x₀ u t = forcedOutput A B C D x₀' u t ↔
        C *ᵥ (NormedSpace.exp ((t : ℝ) • A) *ᵥ x₀) = C *ᵥ (NormedSpace.exp ((t : ℝ) • A) *ᵥ x₀') :=
            by
    intro x₀ x₀' t ht
    rw [← key x₀ t ht, ← key x₀' t ht, sub_left_inj, sub_left_inj]
  exact ⟨fun h x x' hx => h x x' fun t ht => (hfo x x' t ht).2 (hx t ht),
    fun h x x' hx => h x x' fun t ht => (hfo x x' t ht).1 (hx t ht)⟩

/-- `l14:def:operator` (part: the assertions inside the definition) The observability operator
`(𝓛_o x)(t) = Ce^{At}x` (`obsOp`): its formula; `𝒴_T`, the continuous signals on
`[0, T]`, is a vector space on which `⟨y, w⟩ = ∫₀ᵀ y(t)ᵀw(t) dt` is defined and is an inner
product (symmetric, linear in the first argument, `⟨y, y⟩ ≥ 0`, `⟨y, y⟩ = 0` only for
`y = 0` on `[0, T]`); `𝓛_o` maps `ℝⁿ` into `𝒴_T` and is linear.
DECISION: signals are functions `ℝ → Fin p → ℝ`; `𝒴_T` is the set of those continuous on
`[0, T]` (`ContinuousOn y (Set.Icc 0 T)`), two signals being equal in `𝒴_T` when they agree on
`[0, T]`.
Binder scope: the linearity clause parenthesizes the first integral, `a * (∫ …) + b * ∫ …`; without
the parentheses Lean read the second integral
inside the first, which made the clause false. -/
private theorem obsOp_spec (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (T : ℝ) (hT : 0 < T) :
    (∀ (x : Fin n → ℝ) (t : ℝ), obsOp A C x t = C *ᵥ (NormedSpace.exp ((t : ℝ) • A) *ᵥ x)) ∧
    ContinuousOn (0 : ℝ → Fin p → ℝ) (Set.Icc 0 T) ∧
    (∀ (y w : ℝ → Fin p → ℝ) (a b : ℝ), ContinuousOn y (Set.Icc 0 T) →
      ContinuousOn w (Set.Icc 0 T) → ContinuousOn (a • y + b • w) (Set.Icc 0 T)) ∧
    (∀ y w : ℝ → Fin p → ℝ, ContinuousOn y (Set.Icc 0 T) → ContinuousOn w (Set.Icc 0 T) →
      IntervalIntegrable (fun t => y t ⬝ᵥ w t) volume 0 T) ∧
    (∀ y w : ℝ → Fin p → ℝ, ContinuousOn y (Set.Icc 0 T) → ContinuousOn w (Set.Icc 0 T) →
      ∫ t in (0)..T, y t ⬝ᵥ w t = ∫ t in (0)..T, w t ⬝ᵥ y t) ∧
    (∀ (y w v : ℝ → Fin p → ℝ) (a b : ℝ), ContinuousOn y (Set.Icc 0 T) →
      ContinuousOn w (Set.Icc 0 T) → ContinuousOn v (Set.Icc 0 T) →
      ∫ t in (0)..T, (a • y t + b • w t) ⬝ᵥ v t =
        a * (∫ t in (0)..T, y t ⬝ᵥ v t) + b * ∫ t in (0)..T, w t ⬝ᵥ v t) ∧
    (∀ y : ℝ → Fin p → ℝ, ContinuousOn y (Set.Icc 0 T) →
      0 ≤ ∫ t in (0)..T, y t ⬝ᵥ y t ∧
      (∫ t in (0)..T, y t ⬝ᵥ y t = 0 ↔ ∀ t ∈ Set.Icc 0 T, y t = 0)) ∧
    (∀ x : Fin n → ℝ, ContinuousOn (obsOp A C x) (Set.Icc 0 T)) ∧
    (∀ (x x' : Fin n → ℝ) (a b : ℝ),
      obsOp A C (a • x + b • x') = a • obsOp A C x + b • obsOp A C x') := by
  have hII : ∀ y w : ℝ → Fin p → ℝ, ContinuousOn y (Set.Icc 0 T) →
      ContinuousOn w (Set.Icc 0 T) → IntervalIntegrable (fun t => y t ⬝ᵥ w t) volume 0 T :=
    fun y w hy hw => (continuousOn_dotProduct hy hw).intervalIntegrable_of_Icc hT.le
  refine ⟨fun x t => rfl, continuousOn_const,
    fun y w a b hy hw => (hy.const_smul a).add (hw.const_smul b), hII,
    fun y w _ _ => by simp_rw [dotProduct_comm], fun y w v a b hy hw hv => ?_,
    fun y hy => ⟨intervalIntegral.integral_nonneg hT.le fun t _ =>
      Fintype.sum_nonneg fun j => mul_self_nonneg _, ?_⟩,
    fun x => (continuous_obsOp A C x).continuousOn, fun x x' a b => ?_⟩
  · simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [intervalIntegral.integral_add ((hII y v hy hv).const_mul a)
      ((hII w v hw hv).const_mul b), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  · constructor
    · intro h0
      rw [intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae (f := fun t => y t ⬝ᵥ y t)
        hT.le (Filter.Eventually.of_forall fun t => by
          exact Fintype.sum_nonneg fun j => mul_self_nonneg _) (hII y y hy hy),
        Measure.restrict_congr_set Ioc_ae_eq_Icc] at h0
      have := Measure.eqOn_Icc_of_ae_eq volume hT.ne h0 (continuousOn_dotProduct hy hy)
        continuousOn_const
      intro t ht
      exact dotProduct_self_eq_zero.mp (this ht)
    · intro h
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)), intervalIntegral.integral_zero]
      intro t ht
      rw [Set.uIcc_of_le hT.le] at ht
      simp [h t ht]
  · ext t : 1
    simp only [obsOp, Pi.add_apply, Pi.smul_apply, mulVec_add, mulVec_smul]

/-- `l14:thm:injective` Observable on `[0, T]` iff `𝓛_o` is injective, i.e.
`𝓝(𝓛_o) = {x : Ce^{At}x = 0 for all t ∈ [0, T]} = {0}`; in general `𝓝(𝓛_o)` is the set of
initial states with zero output on `[0, T]`, and two initial states produce the same output iff
their difference lies in `𝓝(𝓛_o)`.
DECISION: `𝓝(𝓛_o)` is `{x | 𝓛_o x = 0 on [0, T]}` (equality in `𝒴_T`). -/
private theorem observableOn_iff_injective (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (T : ℝ) (hT : 0 < T) :
    (ObservableOn A C T ↔
      ∀ x x' : Fin n → ℝ, (∀ t ∈ Set.Icc 0 T, obsOp A C x t = obsOp A C x' t) → x = x') ∧
    {x : Fin n → ℝ | ∀ t ∈ Set.Icc 0 T, obsOp A C x t = 0} =
      {x | ∀ t ∈ Set.Icc 0 T, C *ᵥ (NormedSpace.exp ((t : ℝ) • A) *ᵥ x) = 0} ∧
    (ObservableOn A C T ↔ {x : Fin n → ℝ | ∀ t ∈ Set.Icc 0 T, obsOp A C x t = 0} = {0}) ∧
    ∀ x x' : Fin n → ℝ, (∀ t ∈ Set.Icc 0 T, obsOp A C x t = obsOp A C x' t) ↔
      x - x' ∈ {z : Fin n → ℝ | ∀ t ∈ Set.Icc 0 T, obsOp A C z t = 0} := by
  have _ := hT -- `0 < T` is not needed
  have hsub : ∀ x x' t, obsOp A C (x - x') t = obsOp A C x t - obsOp A C x' t :=
    fun x x' t => by simp only [obsOp, mulVec_sub]
  have h4 : ∀ x x' : Fin n → ℝ, (∀ t ∈ Set.Icc 0 T, obsOp A C x t = obsOp A C x' t) ↔
      x - x' ∈ {z : Fin n → ℝ | ∀ t ∈ Set.Icc 0 T, obsOp A C z t = 0} := fun x x' => by
    simp only [Set.mem_ofPred_eq, hsub, sub_eq_zero]
  have h1 : ObservableOn A C T ↔ ∀ x x' : Fin n → ℝ,
      (∀ t ∈ Set.Icc 0 T, obsOp A C x t = obsOp A C x' t) → x = x' := Iff.rfl
  refine ⟨h1, rfl, ?_, h4⟩
  rw [h1]
  constructor
  · intro h
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro hx
      exact h x 0 fun t ht => by rw [hx t ht]; simp [obsOp]
    · rintro rfl t _
      simp [obsOp]
  · intro h x x' hxx
    have : x - x' ∈ ({0} : Set (Fin n → ℝ)) := h ▸ (h4 x x').1 hxx
    exact sub_eq_zero.1 this

/-- `l14:pro:adjoint` The adjoint of `𝓛_o` is `𝓛_o^* y = ∫₀ᵀ e^{Aᵀt}Cᵀy(t) dt`
(`obsAdj`): `⟨𝓛_o x, y⟩_{𝒴_T} = x ⬝ 𝓛_o^* y` for every `x` and every `y ∈ 𝒴_T`; consequently
`𝓛_o^*𝓛_o` is multiplication by the matrix `∫₀ᵀ e^{Aᵀt}CᵀCe^{At} dt`.
DECISION: "is the adjoint" is stated as the defining identity of the adjoint. -/
private theorem obsAdj_adjoint (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (T : ℝ) (hT : 0 < T) :
    (∀ y : ℝ → Fin p → ℝ, obsAdj A C T y = ∫ t in (0)..T, (NormedSpace.exp ((t : ℝ) • A))ᵀ *ᵥ (Cᵀ
        *ᵥ y t)) ∧
    (∀ (x : Fin n → ℝ) (y : ℝ → Fin p → ℝ), ContinuousOn y (Set.Icc 0 T) →
      ∫ t in (0)..T, obsOp A C x t ⬝ᵥ y t = x ⬝ᵥ obsAdj A C T y) ∧
    ∀ x : Fin n → ℝ, obsAdj A C T (obsOp A C x) =
      (Matrix.of fun i j => ∫ t in (0)..T, ((NormedSpace.exp ((t : ℝ) • A))ᵀ * Cᵀ * C *
          NormedSpace.exp ((t : ℝ) • A)) i j) *ᵥ x := by
  refine ⟨fun y => rfl, fun x y hy => obsOp_dot A C hT.le x hy, fun x => ?_⟩
  rw [obsAdj_obsOp]
  rfl

/-- `l14:pro:nullspace` `𝓝(𝓛_o) = 𝓝(𝓛_o^*𝓛_o)` and `𝓡(𝓛_o^*) = 𝓝(𝓛_o)^⊥`; in particular
`𝓛_o` is injective iff the `n × n` matrix `𝓛_o^*𝓛_o` is invertible.
DECISION: `𝓡(𝓛_o^*)` is the image of `𝒴_T` (signals continuous on `[0, T]`); `⊥` is with
respect to the dot product; invertibility of `𝓛_o^*𝓛_o` is bijectivity of
`x ↦ 𝓛_o^*(𝓛_o x)` (as in Ch. 13's `range_reachOp`). -/
private theorem obs_nullspace (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (T : ℝ) (hT : 0 < T) :
    {x : Fin n → ℝ | ∀ t ∈ Set.Icc 0 T, obsOp A C x t = 0} =
      {x | obsAdj A C T (obsOp A C x) = 0} ∧
    {v : Fin n → ℝ | ∃ y : ℝ → Fin p → ℝ, ContinuousOn y (Set.Icc 0 T) ∧ obsAdj A C T y = v} =
      {v | ∀ x ∈ {x : Fin n → ℝ | ∀ t ∈ Set.Icc 0 T, obsOp A C x t = 0}, x ⬝ᵥ v = 0} ∧
    ((∀ x x' : Fin n → ℝ, (∀ t ∈ Set.Icc 0 T, obsOp A C x t = obsOp A C x' t) → x = x') ↔
      Function.Bijective (fun x => obsAdj A C T (obsOp A C x))) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [obsNull_eq_ker A C hT]
    ext x
    simp only [SetLike.mem_coe, LinearMap.mem_ker, mulVecLin_apply, Set.mem_ofPred_eq,
      obsAdj_obsOp]
  · rw [obsAdj_image_eq A C hT, obsGramian_range_eq_orth, obsNull_eq_ker A C hT]
  · change ObservableOn A C T ↔ _
    rw [observableOn_iff_isUnit_obsGramian A C hT, ← Matrix.isUnit_iff_isUnit_det]
    simp only [obsAdj_obsOp]
    exact ⟨fun h => ⟨Matrix.mulVec_injective_iff_isUnit.2 h,
      Matrix.mulVec_surjective_iff_isUnit.2 h⟩, fun h => Matrix.mulVec_injective_iff_isUnit.1 h.1⟩

/-- The two forms of the observability Gramian:
`W_o(0, T) = ∫₀ᵀ e^{Aᵀ(T-τ)}CᵀCe^{A(T-τ)} dτ`, written `∫₀ᵀ (e^{A(T-τ)})ᵀCᵀCe^{A(T-τ)} dτ` and
integrated entry by entry, for every real `T`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 14.3. -/
@[blueprint "thm:obsGramian-eq-shifted"
  (title := "The two forms of the observability Gramian")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$ and
    $T \in \mathbb{R}$. Then (\cref{def:obsGramian})
    \[
    W_o(0, T) = \int_0^T \bigl(e^{A(T-\tau)}\bigr)^{\mathsf T} C^{\mathsf T} C
    e^{A(T-\tau)}\,d\tau ,
    \]
    integrated entry by entry.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~14.3.
  -/)
  (proof := /-- Substitute $t = T - \tau$ in each entry of
    $\int_0^T (e^{At})^{\mathsf T} C^{\mathsf T} Ce^{At}\,dt$. -/)]
theorem obsGramian_eq_shifted (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (T : ℝ) :
    obsGramian A C T =
      Matrix.of fun i j => ∫ τ in (0)..T, ((NormedSpace.exp (((T - τ) : ℝ) • A))ᵀ * Cᵀ * C *
          NormedSpace.exp (((T - τ) : ℝ) • A)) i j := by
  ext i j
  have := intervalIntegral.integral_comp_sub_left
    (fun s => ((NormedSpace.exp ((s : ℝ) • A))ᵀ * Cᵀ * C * NormedSpace.exp ((s : ℝ) • A)) i j) (a
        := 0) (b := T) T
  simp only [sub_self, sub_zero] at this
  simp only [obsGramian, of_apply, this]

/-- `l14:thm:gramian` Observable on `[0, T]` iff `W_o(0, T)` is invertible, equivalently
`W_o(0, T) > 0`; the unobservable subspace `𝓝(𝓛_o) = 𝓝(W_o(0, T)) = {x : Ce^{At}x = 0 on
[0, T]}`, and its orthogonal complement is `𝓡(W_o(0, T)) = 𝓡(𝓛_o^*)`.
DECISION: invertible = `IsUnit det`; `> 0` = `PosDef`; `𝓡(𝓛_o^*)` is the image of `𝒴_T`;
`⊥` is with respect to the dot product. -/
private theorem observableOn_iff_obsGramian (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (T : ℝ) (hT : 0 < T) :
    (ObservableOn A C T ↔ IsUnit (obsGramian A C T).det) ∧
    (ObservableOn A C T ↔ (obsGramian A C T).PosDef) ∧
    {x : Fin n → ℝ | ∀ t ∈ Set.Icc 0 T, obsOp A C x t = 0} =
      (LinearMap.ker (obsGramian A C T).mulVecLin : Set (Fin n → ℝ)) ∧
    (LinearMap.ker (obsGramian A C T).mulVecLin : Set (Fin n → ℝ)) =
      {x | ∀ t ∈ Set.Icc 0 T, C *ᵥ (NormedSpace.exp ((t : ℝ) • A) *ᵥ x) = 0} ∧
    {z : Fin n → ℝ | ∀ x ∈ (LinearMap.ker (obsGramian A C T).mulVecLin : Set (Fin n → ℝ)),
      x ⬝ᵥ z = 0} = (LinearMap.range (obsGramian A C T).mulVecLin : Set (Fin n → ℝ)) ∧
    (LinearMap.range (obsGramian A C T).mulVecLin : Set (Fin n → ℝ)) =
      {v | ∃ y : ℝ → Fin p → ℝ, ContinuousOn y (Set.Icc 0 T) ∧ obsAdj A C T y = v} := by
  refine ⟨observableOn_iff_isUnit_obsGramian A C hT, ?_, obsNull_eq_ker A C hT, ?_,
    (obsGramian_range_eq_orth A C T).symm, (obsAdj_image_eq A C hT).symm⟩
  · rw [observableOn_iff_controllableOn A C hT, controllableOn_iff_gramian_posDef _ _ hT,
      obsGramian_eq_gramian]
  · ext x
    simp only [SetLike.mem_coe, LinearMap.mem_ker, mulVecLin_apply, Set.mem_ofPred_eq,
      obsGramian_mulVec_eq_zero_iff A C hT]

/-- `l14:pro:gramianode` As a function of the length `T`, `d/dT W_o(0, T) = AᵀW_o(0, T) +
W_o(0, T)A + CᵀC`, and `W_o(0, 0) = 0`.
DECISION: entrywise `HasDerivAt` (no matrix norm). DECISION: for every real `T` (as Ch. 13's
`gramian_hasDerivAt`; the identity holds for every `T`). -/
private theorem obsGramian_hasDerivAt (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    :
    (∀ T : ℝ, ∀ i j : Fin n,
      HasDerivAt (fun S => obsGramian A C S i j)
        ((Aᵀ * obsGramian A C T + obsGramian A C T * A + Cᵀ * C) i j) T) ∧
    obsGramian A C 0 = 0 := by
  obtain ⟨h1, h2⟩ := gramian_hasDerivAt Aᵀ Cᵀ
  simp only [transpose_transpose] at h1
  refine ⟨fun T i j => ?_, by rw [obsGramian_eq_gramian, h2]⟩
  simp only [obsGramian_eq_gramian]
  exact h1 T i j

/-- `l14:thm:reconstruct` If observable on `[0, T]` and `y ∈ 𝒴_T` is any record, then
`x̂(0) = W_o(0, T)⁻¹𝓛_o^*y = [∫₀ᵀ e^{Aᵀt}CᵀCe^{At}dt]⁻¹ ∫₀ᵀ e^{Aᵀt}Cᵀy(t)dt` is the unique
minimizer over `x ∈ ℝⁿ` of `‖y - 𝓛_o x‖²_{𝒴_T} = ∫₀ᵀ ‖y(t) - Ce^{At}x‖₂² dt`; if `y` was produced
by the system from `x(0)` (on `[0, T]`), then `x̂(0) = x(0)`.
DECISION: `‖·‖₂²` is a dot product; "unique minimizer" is: `J(x̂) ≤ J(x)` for every `x`, and
`J(x) = J(x̂)` only for `x = x̂`. -/
private theorem lsq_reconstruct (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (T : ℝ) (hT : 0 < T) (ho : ObservableOn A C T) (y : ℝ → Fin p → ℝ)
    (hy : ContinuousOn y (Set.Icc 0 T)) :
    let J : (Fin n → ℝ) → ℝ := fun x =>
      ∫ t in (0)..T, (y t - C *ᵥ (NormedSpace.exp ((t : ℝ) • A) *ᵥ x)) ⬝ᵥ (y t - C *ᵥ
          (NormedSpace.exp ((t : ℝ) • A) *ᵥ x))
    let xh := (obsGramian A C T)⁻¹ *ᵥ obsAdj A C T y
    xh = (Matrix.of fun i j => ∫ t in (0)..T, ((NormedSpace.exp ((t : ℝ) • A))ᵀ * Cᵀ * C *
        NormedSpace.exp ((t : ℝ) • A)) i j)⁻¹ *ᵥ
      ∫ t in (0)..T, (NormedSpace.exp ((t : ℝ) • A))ᵀ *ᵥ (Cᵀ *ᵥ y t) ∧
    (∀ x : Fin n → ℝ, J x = ∫ t in (0)..T, (y t - obsOp A C x t) ⬝ᵥ (y t - obsOp A C x t)) ∧
    (∀ x : Fin n → ℝ, J xh ≤ J x) ∧
    (∀ x : Fin n → ℝ, J x = J xh → x = xh) ∧
    ∀ x₀ : Fin n → ℝ, (∀ t ∈ Set.Icc 0 T, y t = C *ᵥ (NormedSpace.exp ((t : ℝ) • A) *ᵥ x₀)) → xh =
        x₀ := by
  intro J xh
  have hpd := ((observableOn_iff_obsGramian A C T hT).2.1).1 ho
  have hWu : IsUnit (obsGramian A C T).det := isUnit_iff_ne_zero.mpr hpd.det_pos.ne'
  have hWxh : obsGramian A C T *ᵥ xh = obsAdj A C T y := by
    simp only [xh, mulVec_mulVec, mul_nonsing_inv _ hWu, one_mulVec]
  have hI : ∀ {f g : ℝ → Fin p → ℝ}, ContinuousOn f (Set.Icc 0 T) →
      ContinuousOn g (Set.Icc 0 T) → IntervalIntegrable (fun t => f t ⬝ᵥ g t) volume 0 T :=
    fun hf hg => (continuousOn_dotProduct hf hg).intervalIntegrable_of_Icc hT.le
  have hr : ContinuousOn (fun t => y t - obsOp A C xh t) (Set.Icc 0 T) :=
    hy.sub (continuous_obsOp A C xh).continuousOn
  have hadj : obsAdj A C T (fun t => y t - obsOp A C xh t) = 0 := by
    have h1 : ContinuousOn (fun t => (NormedSpace.exp ((t : ℝ) • A))ᵀ *ᵥ (Cᵀ *ᵥ y t)) (Set.Icc 0 T)
        :=
      continuousOn_mulVec (continuous_expm A).matrix_transpose.continuousOn
        (continuousOn_mulVec continuousOn_const hy)
    have h2 : Continuous fun t => (NormedSpace.exp ((t : ℝ) • A))ᵀ *ᵥ (Cᵀ *ᵥ obsOp A C xh t) :=
      (continuous_expm A).matrix_transpose.matrix_mulVec
        (continuous_const.matrix_mulVec (continuous_obsOp A C xh))
    have e1 : (∫ t in (0)..T, (NormedSpace.exp ((t : ℝ) • A))ᵀ *ᵥ (Cᵀ *ᵥ y t)) = obsAdj A C T y :=
        rfl
    have e2 : (∫ t in (0)..T, (NormedSpace.exp ((t : ℝ) • A))ᵀ *ᵥ (Cᵀ *ᵥ obsOp A C xh t)) =
      obsAdj A C T (obsOp A C xh) := rfl
    simp only [obsAdj, mulVec_sub]
    rw [intervalIntegral.integral_sub (h1.intervalIntegrable_of_Icc hT.le)
      (h2.intervalIntegrable 0 T), e1, e2, obsAdj_obsOp, hWxh, sub_self]
  have hJ : ∀ x, J x = J xh + (x - xh) ⬝ᵥ (obsGramian A C T *ᵥ (x - xh)) := by
    intro x
    have hd := (continuous_obsOp A C (x - xh)).continuousOn (s := Set.Icc 0 T)
    have hpt : ∀ t, (y t - C *ᵥ (NormedSpace.exp ((t : ℝ) • A) *ᵥ x)) ⬝ᵥ (y t - C *ᵥ
        (NormedSpace.exp ((t : ℝ) • A) *ᵥ x)) =
        (y t - obsOp A C xh t) ⬝ᵥ (y t - obsOp A C xh t) -
          2 * (obsOp A C (x - xh) t ⬝ᵥ (y t - obsOp A C xh t)) +
          obsOp A C (x - xh) t ⬝ᵥ obsOp A C (x - xh) t := by
      intro t
      have : y t - C *ᵥ (NormedSpace.exp ((t : ℝ) • A) *ᵥ x) = (y t - obsOp A C xh t) - obsOp A C
          (x - xh) t := by
        simp only [obsOp, mulVec_sub]
        abel
      rw [this, sub_dotProduct_sub_self]
    have hJx : J x = ∫ t in (0)..T, ((y t - obsOp A C xh t) ⬝ᵥ (y t - obsOp A C xh t) -
          2 * (obsOp A C (x - xh) t ⬝ᵥ (y t - obsOp A C xh t)) +
          obsOp A C (x - xh) t ⬝ᵥ obsOp A C (x - xh) t) := by
      simp only [J, hpt]
    rw [hJx, intervalIntegral.integral_add ((hI hr hr).sub ((hI hd hr).const_mul 2)) (hI hd hd),
      intervalIntegral.integral_sub (hI hr hr) ((hI hd hr).const_mul 2),
      intervalIntegral.integral_const_mul, obsOp_dot A C hT.le _ hr, hadj,
      obsOp_dot A C hT.le _ hd, obsAdj_obsOp, dotProduct_zero, mul_zero, sub_zero]
    rfl
  have hpos : ∀ d : Fin n → ℝ, d ≠ 0 → 0 < d ⬝ᵥ (obsGramian A C T *ᵥ d) := fun d hd => by
    simpa [star_trivial] using hpd.dotProduct_mulVec_pos hd
  refine ⟨rfl, fun x => rfl, fun x => ?_, fun x hx => ?_, fun x₀ hx₀ => ?_⟩
  · rw [hJ x, le_add_iff_nonneg_right]
    by_cases hd : x - xh = 0
    · rw [hd, mulVec_zero, dotProduct_zero]
    · exact (hpos _ hd).le
  · by_contra hne
    have := hpos (x - xh) (sub_ne_zero.2 hne)
    rw [hJ x] at hx
    linarith
  · have hy' : obsAdj A C T y = obsGramian A C T *ᵥ x₀ := by
      rw [← obsAdj_obsOp]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hT.le] at ht
      simp only [hx₀ t ht, obsOp]
    simp only [xh, hy', mulVec_mulVec, nonsing_inv_mul _ hWu, one_mulVec]

/-- On `[0, T]`, `T > 0`, for a fixed `t₁ ∈ [0, T]`, the following are equivalent: (i) `ẋ = Ax`,
`y = Cx` is observable on `[0, T]` (`x(0)` is determined by the output); (ii) reconstructibility:
two initial states with the same output on `[0, T]` have the same final state `e^{AT}x(0)`;
(iii) two initial states with the same output on `[0, T]` have the same state `e^{At₁}x(0)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 14.5. -/
@[blueprint "thm:observability-notions-tfae"
  (title := "Three notions of observability")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$, $T > 0$
    and $t_1 \in [0, T]$. The following are equivalent:
    \begin{enumerate}[label=(\roman*)]
    \item $\dot x = Ax$, $y = Cx$ is observable on $[0, T]$ (\cref{def:observableOn});
    \item for all $x, \hat x \in \mathbb{R}^n$ with $Ce^{At}x = Ce^{At}\hat x$ for every
      $t \in [0, T]$, $e^{AT}x = e^{AT}\hat x$;
    \item for all $x, \hat x \in \mathbb{R}^n$ with $Ce^{At}x = Ce^{At}\hat x$ for every
      $t \in [0, T]$, $e^{At_1}x = e^{At_1}\hat x$.
    \end{enumerate}

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~14.5.
  -/)
  (proof := /-- (i) implies (ii) and (iii), since equal initial states have equal states at every
    time. Conversely $e^{AT}$ and $e^{At_1}$ are invertible, so $e^{AT}x = e^{AT}\hat x$, or
    $e^{At_1}x = e^{At_1}\hat x$, gives $x = \hat x$. -/)]
theorem observability_notions_tfae (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (T : ℝ) (hT : 0 < T) (t₁ : ℝ) (ht₁ : t₁ ∈ Set.Icc 0 T) :
    List.TFAE [ObservableOn A C T,
      ∀ x x' : Fin n → ℝ, (∀ t ∈ Set.Icc 0 T, C *ᵥ (NormedSpace.exp ((t : ℝ) • A) *ᵥ x) = C *ᵥ
          (NormedSpace.exp ((t : ℝ) • A) *ᵥ x')) →
        NormedSpace.exp ((T : ℝ) • A) *ᵥ x = NormedSpace.exp ((T : ℝ) • A) *ᵥ x',
      ∀ x x' : Fin n → ℝ, (∀ t ∈ Set.Icc 0 T, C *ᵥ (NormedSpace.exp ((t : ℝ) • A) *ᵥ x) = C *ᵥ
          (NormedSpace.exp ((t : ℝ) • A) *ᵥ x')) →
        NormedSpace.exp ((t₁ : ℝ) • A) *ᵥ x = NormedSpace.exp ((t₁ : ℝ) • A) *ᵥ x'] := by
  have _ := hT -- `0 < T` is not needed
  have _ := ht₁ -- `t₁ ∈ [0, T]` is not needed
  tfae_have 1 → 2 := fun h x x' hx => by rw [h x x' hx]
  tfae_have 2 → 1 := fun h x x' hx => expm_mulVec_injective A T (h x x' hx)
  tfae_have 1 → 3 := fun h x x' hx => by rw [h x x' hx]
  tfae_have 3 → 1 := fun h x x' hx => expm_mulVec_injective A t₁ (h x x' hx)
  tfae_finish

/-- For `T > 0`, the zero-input response `y(t) = Ce^{At}x` of `ẋ = Ax`, `y = Cx` from `x(0) = x`
has energy `∫₀ᵀ ‖y(t)‖₂² dt = xᵀW_o(0, T)x`. The infinite-horizon counterpart, for a Hurwitz `A`
and any symmetric weight, is ControlLib's `integral_quadForm_exp_smul_mulVec_eq`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 14.6. -/
@[blueprint "thm:outputEnergy"
  (title := "Output energy")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$, $T > 0$
    and $x \in \mathbb{R}^n$. Then (\cref{def:obsGramian})
    \[
    \int_0^T \bigl(Ce^{At}x\bigr)^{\mathsf T}\bigl(Ce^{At}x\bigr)\,dt = x^{\mathsf T} W_o(0, T)\,x ,
    \]
    that is, the zero-input response $y(t) = Ce^{At}x$ from $x(0) = x$ has energy
    $\int_0^T \lVert y(t)\rVert_2^2\,dt = x^{\mathsf T} W_o(0, T)x$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~14.6.
  -/)
  (proof := /-- $(Ce^{At}x)^{\mathsf T}(Ce^{At}x) = x^{\mathsf T}(e^{At})^{\mathsf T} C^{\mathsf T}
    Ce^{At}x$, and the constant vector $x$ comes out of the integral on both sides. -/)]
theorem outputEnergy (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (T : ℝ) (hT : 0 < T) (x : Fin n → ℝ) :
    ∫ t in (0)..T, (C *ᵥ (NormedSpace.exp ((t : ℝ) • A) *ᵥ x)) ⬝ᵥ (C *ᵥ (NormedSpace.exp ((t : ℝ) •
        A) *ᵥ x)) =
      x ⬝ᵥ (obsGramian A C T *ᵥ x) := by
  have _ := hT -- `0 < T` is not needed
  rw [obsGramian_eq_gramian, gramian_quad]
  simp only [vecMul_expm_transpose]

/-- `l14:pro:ellipsoid` If observable on `[0, T]`, the set `𝒬_T` of initial states whose output
on `[0, T]` has energy at most one is `{x : xᵀW_o(0, T)x ≤ 1} = {W_o(0, T)^{-1/2}v : ‖v‖₂ ≤ 1}`;
its principal semi-axes have the directions `vᵢ` and lengths `1/√λᵢ` of the eigenpairs of
`W_o(0, T)` (an orthonormal eigenbasis exists).
DECISION: `W^{-1/2}` is any positive semidefinite `S` with `S * S = W⁻¹` (one exists; it is
unique). DECISION: "semi-axis of length `1/√λ` in direction `v`" is: for a unit eigenvector `v`
with eigenvalue `λ`, `λ > 0` and `s • v ∈ 𝒬_T ↔ |s| ≤ 1/√λ`. `‖v‖₂ ≤ 1` is `v ⬝ v ≤ 1`. -/
private theorem quiet_ellipsoid (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (T : ℝ) (hT : 0 < T) (ho : ObservableOn A C T) :
    {x : Fin n → ℝ | ∫ t in (0)..T, (C *ᵥ (NormedSpace.exp ((t : ℝ) • A) *ᵥ x)) ⬝ᵥ (C *ᵥ
        (NormedSpace.exp ((t : ℝ) • A) *ᵥ x)) ≤ 1} =
      {x | x ⬝ᵥ (obsGramian A C T *ᵥ x) ≤ 1} ∧
    (∃ S : Matrix (Fin n) (Fin n) ℝ, S.PosSemidef ∧ S * S = (obsGramian A C T)⁻¹) ∧
    (∀ S : Matrix (Fin n) (Fin n) ℝ, S.PosSemidef → S * S = (obsGramian A C T)⁻¹ →
      {x : Fin n → ℝ | x ⬝ᵥ (obsGramian A C T *ᵥ x) ≤ 1} =
        {x | ∃ v : Fin n → ℝ, v ⬝ᵥ v ≤ 1 ∧ x = S *ᵥ v}) ∧
    (∃ (v : Fin n → Fin n → ℝ) (lam : Fin n → ℝ),
      (∀ i j, v i ⬝ᵥ v j = if i = j then 1 else 0) ∧
      ∀ i, obsGramian A C T *ᵥ v i = lam i • v i) ∧
    ∀ (lam : ℝ) (v : Fin n → ℝ), v ⬝ᵥ v = 1 → obsGramian A C T *ᵥ v = lam • v →
      0 < lam ∧ ∀ s : ℝ,
        (s • v ∈ {x : Fin n → ℝ | x ⬝ᵥ (obsGramian A C T *ᵥ x) ≤ 1} ↔ |s| ≤ 1 / Real.sqrt lam) := by
  have hpd := ((observableOn_iff_obsGramian A C T hT).2.1).1 ho
  have hWu : IsUnit (obsGramian A C T).det := isUnit_iff_ne_zero.mpr hpd.det_pos.ne'
  have hE : {x : Fin n → ℝ |
      ∫ t in (0)..T, (C *ᵥ (NormedSpace.exp ((t : ℝ) • A) *ᵥ x)) ⬝ᵥ (C *ᵥ (NormedSpace.exp ((t : ℝ)
          • A) *ᵥ x)) ≤ 1} =
      {x | x ⬝ᵥ (obsGramian A C T *ᵥ x) ≤ 1} := by
    ext x
    simp only [Set.mem_ofPred_eq, outputEnergy A C T hT x]
  refine ⟨hE, exists_psd_sqrt hpd.inv.posSemidef, fun S hS hSS => ?_, ?_,
    fun lam v hv hev => ?_⟩
  · have hSt : Sᵀ = S := by
      have := hS.1; rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
    have hSu : IsUnit S.det := by
      have := isUnit_nonsing_inv_det _ hWu
      rw [← hSS, det_mul] at this
      exact isUnit_of_mul_isUnit_left this
    have hWS : obsGramian A C T = (S * S)⁻¹ := by rw [hSS, nonsing_inv_nonsing_inv _ hWu]
    ext x
    constructor
    · intro hx
      have hx' : x = S *ᵥ (S⁻¹ *ᵥ x) := by
        rw [mulVec_mulVec, mul_nonsing_inv _ hSu, one_mulVec]
      refine ⟨S⁻¹ *ᵥ x, ?_, hx'⟩
      rw [← dotProduct_sq_inv_mulVec hSt hSu, ← hx', ← hWS]
      exact hx
    · rintro ⟨v, hv, rfl⟩
      rw [Set.mem_ofPred_eq, hWS, dotProduct_sq_inv_mulVec hSt hSu]
      exact hv
  · refine ⟨fun i => ⇑(hpd.1.eigenvectorBasis i), hpd.1.eigenvalues, fun i j => ?_,
      fun i => hpd.1.mulVec_eigenvectorBasis i⟩
    have := orthonormal_iff_ite.mp hpd.1.eigenvectorBasis.orthonormal i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at this
    exact this
  · have hv0 : v ≠ 0 := by rintro rfl; simp at hv
    have hlam : 0 < lam := by
      have := hpd.dotProduct_mulVec_pos hv0
      rwa [hev, star_trivial, dotProduct_smul, hv, smul_eq_mul, mul_one] at this
    refine ⟨hlam, fun s => ?_⟩
    have hq : (s • v) ⬝ᵥ (obsGramian A C T *ᵥ (s • v)) = (|s| * Real.sqrt lam) ^ 2 := by
      rw [mulVec_smul, hev, smul_smul, smul_dotProduct, dotProduct_smul, hv, mul_pow, sq_abs,
        Real.sq_sqrt hlam.le, smul_eq_mul, smul_eq_mul]
      ring
    rw [Set.mem_ofPred_eq, hq, le_div_iff₀ (Real.sqrt_pos.2 hlam),
      pow_le_one_iff_of_nonneg (mul_nonneg (abs_nonneg s) (Real.sqrt_nonneg lam)) two_ne_zero]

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

/-- `l14:cor:unobservable` For every `T > 0`, `𝓝(W_o(0, T)) = 𝓝(𝒪)` and
`𝓡(W_o(0, T)) = 𝓡(𝒪ᵀ)`; the unobservable subspace on any positive interval is `𝓝(𝒪)`;
`n - rank 𝒪 = dim 𝓝(𝒪)`; `𝓝(𝒪)` is `A`-invariant.
"the number of independent directions the sensors cannot see" is excluded (remark). -/
private theorem unobservable_subspace (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    :
    (∀ T : ℝ, 0 < T →
      LinearMap.ker (obsGramian A C T).mulVecLin = LinearMap.ker (observabilityMatrix A
          C).mulVecLin ∧
      LinearMap.range (obsGramian A C T).mulVecLin =
        LinearMap.range (observabilityMatrix A C)ᵀ.mulVecLin ∧
      {x : Fin n → ℝ | ∀ t ∈ Set.Icc 0 T, C *ᵥ (NormedSpace.exp ((t : ℝ) • A) *ᵥ x) = 0} =
        (LinearMap.ker (observabilityMatrix A C).mulVecLin : Set (Fin n → ℝ))) ∧
    n - (observabilityMatrix A C).rank = Module.finrank ℝ (LinearMap.ker (observabilityMatrix A
        C).mulVecLin) ∧
    ∀ x ∈ LinearMap.ker (observabilityMatrix A C).mulVecLin,
      A *ᵥ x ∈ LinearMap.ker (observabilityMatrix A C).mulVecLin := by
  refine ⟨fun T hT => ⟨?_, ?_, ?_⟩, ?_, fun x hx => ?_⟩
  · ext x
    simp only [LinearMap.mem_ker, mulVecLin_apply, obsGramian_mulVec_eq_zero_iff A C hT,
      obsMatrix_mulVec_eq_zero_iff, obs_expm_iff_pow A C hT]
  · rw [obsGramian_eq_gramian, range_gramian_eq_range_ctrb _ _ hT, obsMatrix_transpose]
  · ext x
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe, LinearMap.mem_ker, mulVecLin_apply,
      obsMatrix_mulVec_eq_zero_iff, obs_expm_iff_pow A C hT]
  · have := LinearMap.finrank_range_add_finrank_ker (observabilityMatrix A C).mulVecLin
    rw [Module.finrank_fin_fun] at this
    rw [Matrix.rank]
    omega
  · simp only [LinearMap.mem_ker, mulVecLin_apply, obsMatrix_mulVec_eq_zero_iff] at hx ⊢
    intro k
    rw [show A ^ k *ᵥ (A *ᵥ x) = A ^ (k + 1) *ᵥ x by rw [mulVec_mulVec, ← pow_succ]]
    exact hx (k + 1)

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

/-- `l14:thm:pbheig` Not observable iff some `λ ∈ ℂ` and nonzero `η ∈ ℂⁿ` have `Aη = λη` and
`Cη = 0`.
DECISION: "observable" on a fixed `[0, T]`, `T > 0`, as in the approved Ch. 13 PBH statements
(`not_controllableOn_iff_exists_left_eigvec`). -/
private theorem pbh_eigenvector_obs (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (T : ℝ) (hT : 0 < T) :
    ¬ ObservableOn A C T ↔
      ∃ (μ : ℂ) (η : Fin n → ℂ), η ≠ 0 ∧ complexify A *ᵥ η = μ • η ∧ complexify C *ᵥ η = 0 := by
  rw [observableOn_iff_controllableOn A C hT, not_controllableOn_iff_exists_left_eigvec _ _ hT]
  simp only [complexify_transpose, vecMul_transpose]
  constructor
  · rintro ⟨η, μ, h1, h2, h3⟩
    exact ⟨μ, η, h1, h2, h3⟩
  · rintro ⟨μ, η, h1, h2, h3⟩
    exact ⟨η, μ, h1, h2, h3⟩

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
      (fromRows (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify C)).rank = n) := by
  rw [observableOn_iff_controllableOn A C hT]
  simp only [rank_fromRows_eq]
  refine ⟨pbh_rank_all _ _ T hT, ?_⟩
  rw [controllableOn_iff_pbh_rank _ _ hT, spectrum_complexify_transpose]

/-- `l14:thm:main` (part: (i)–(v) and the Hurwitz clause) For any `T > 0` the following are
equivalent: (i) observable on `[0, T]`; (ii) `W_o(0, T)` invertible; (iii)
`rank [Cᵀ, AᵀCᵀ, …, (Aᵀ)^{n-1}Cᵀ] = n`, i.e. `rank 𝒪(A, C) = n`; (iv) no eigenvector `η` of `A`
has `Cη = 0`; (v) `rank [λI - A; C] = n` for every `λ ∈ σ(A)`. When `A` is Hurwitz each is also
equivalent to positive definiteness of the solution of `AᵀW + WA = -CᵀC`. Condition (vi) is
`observability_tfae_jordan`.
DECISION: (iii) appears in both of its forms (`𝒞(Aᵀ, Cᵀ)` and `𝒪(A, C)`) in the list.
DECISION: the Hurwitz clause is stated for every solution `W` (it is unique). DECISION: split
as Ch. 13's `controllability_tfae` / `controllability_tfae_jordan`, so (i)–(v) do not wait for
(vi). -/
private theorem observability_tfae (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (T : ℝ) (hT : 0 < T) :
    List.TFAE [ObservableOn A C T,
      IsUnit (obsGramian A C T).det,
      (controllabilityMatrix Aᵀ Cᵀ).rank = n,
      (observabilityMatrix A C).rank = n,
      ¬ ∃ (μ : ℂ) (η : Fin n → ℂ), η ≠ 0 ∧ complexify A *ᵥ η = μ • η ∧ complexify C *ᵥ η = 0,
      ∀ μ ∈ spectrum ℂ (complexify A),
        (fromRows (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify C)).rank = n] ∧
    (IsHurwitz A → ∀ W : Matrix (Fin n) (Fin n) ℝ, Aᵀ * W + W * A = -(Cᵀ * C) →
      (ObservableOn A C T ↔ W.PosDef)) := by
  refine ⟨?_, fun hH W hW => ?_⟩
  · tfae_have 1 ↔ 2 := observableOn_iff_isUnit_obsGramian A C hT
    tfae_have 1 ↔ 3 := by
      rw [observableOn_iff_controllableOn A C hT, controllableOn_iff_rank_ctrb _ _ hT]
    tfae_have 1 ↔ 4 := observableOn_iff_rank A C hT
    tfae_have 1 ↔ 5 := by rw [← pbh_eigenvector_obs A C T hT, not_not]
    tfae_have 1 ↔ 6 := (pbh_rank_obs A C T hT).2
    tfae_finish
  · have hH' : IsHurwitz Aᵀ := by
      rw [isHurwitz_iff_forall_mem_spectrum]
      rw [spectrum_complexify_transpose]
      exact (isHurwitz_iff_forall_mem_spectrum A).1 hH
    rw [observableOn_iff_controllableOn A C hT]
    exact (controllability_tfae Aᵀ Cᵀ T hT).2 hH' W (by simpa only [transpose_transpose] using hW)

/-- `l14:def:dt` Observable and reconstructible in `N` steps (`ObservableIn`,
`ReconstructibleIn`), unfolded through the `dtState` with zero input:
`x(0)` (resp. `x(N)`) is determined by `y(0), …, y(N-1)`, `y(t) = Cx(t)`.
DECISION: `x(t+1) = Ax(t)` is `dtState A 0 x₀ 0` (any input count `m`; here `m = 1`). -/
private theorem dt_obs_defs (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (N : ℕ) :
    (ObservableIn A C N ↔ ∀ x x' : Fin n → ℝ,
      (∀ t < N, C *ᵥ dtState A (0 : Matrix (Fin n) (Fin 1) ℝ) x (fun _ => 0) t =
        C *ᵥ dtState A (0 : Matrix (Fin n) (Fin 1) ℝ) x' (fun _ => 0) t) → x = x') ∧
    (ReconstructibleIn A C N ↔ ∀ x x' : Fin n → ℝ,
      (∀ t < N, C *ᵥ dtState A (0 : Matrix (Fin n) (Fin 1) ℝ) x (fun _ => 0) t =
        C *ᵥ dtState A (0 : Matrix (Fin n) (Fin 1) ℝ) x' (fun _ => 0) t) →
      dtState A (0 : Matrix (Fin n) (Fin 1) ℝ) x (fun _ => 0) N =
        dtState A (0 : Matrix (Fin n) (Fin 1) ℝ) x' (fun _ => 0) N) := by
  simp only [dtState_free]
  exact ⟨Iff.rfl, Iff.rfl⟩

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
    ((observabilityMatrix A C).rank = n → ObservableIn A C n) := by
  have hrank : ∀ N, ObservableIn A C N ↔ (obsMatrixN A C N).rank = n := fun N => by
    rw [observableIn_iff_ker, rank_eq_iff_mulVec]
  have hmono : ∀ N N' : ℕ, N ≤ N' →
      LinearMap.ker (obsMatrixN A C N').mulVecLin ≤ LinearMap.ker (obsMatrixN A C N).mulVecLin := by
    intro N N' hN x hx
    simp only [LinearMap.mem_ker, mulVecLin_apply, obsMatrixN_mulVec_eq_zero_iff] at hx ⊢
    exact fun k hk => hx k (lt_of_lt_of_le hk hN)
  have hall : ∀ x, obsMatrixN A C n *ᵥ x = 0 → ∀ k : ℕ, C *ᵥ (A ^ k *ᵥ x) = 0 := by
    intro x hx k
    rw [obsMatrixN_mulVec_eq_zero_iff] at hx
    rw [← vecMul_pow_transpose]
    exact vecMul_pow_of_lt _ _ x (fun k hk => by rw [vecMul_pow_transpose]; exact hx k hk) k
  have hconst : ∀ N : ℕ, n ≤ N →
      LinearMap.ker (obsMatrixN A C N).mulVecLin = LinearMap.ker (obsMatrixN A C n).mulVecLin := by
    intro N hN
    refine le_antisymm (hmono n N hN) fun x hx => ?_
    simp only [LinearMap.mem_ker, mulVecLin_apply] at hx ⊢
    rw [obsMatrixN_mulVec_eq_zero_iff]
    exact fun k _ => hall x hx k
  have hO : observabilityMatrix A C = obsMatrixN A C n := rfl
  refine ⟨hrank, hmono, hconst, ⟨fun ⟨N, hN⟩ => ?_, fun h => ⟨n, (hrank n).2 (hO ▸ h)⟩⟩, rfl,
    fun h => (hrank n).2 (hO ▸ h)⟩
  rw [hO, ← hrank, observableIn_iff_ker]
  intro x hx
  rw [observableIn_iff_ker] at hN
  refine hN x ?_
  rw [obsMatrixN_mulVec_eq_zero_iff]
  exact fun k _ => hall x hx k

/-- If `x(t+1) = Ax(t)`, `y(t) = Cx(t)` is observable in `N < n` steps (`ObservableIn`), then the
output has more than one component, `p > 1`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 14.11. -/
@[blueprint "thm:dt-observable-lt-imp"
  (title := "Observability in fewer than n steps needs several outputs")
  (latexEnv := "corollary")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$ and
    $N < n$. If the system $x(t+1) = Ax(t)$, $y(t) = Cx(t)$ is observable in $N$ steps
    (\cref{def:observableIn}), then $p > 1$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~14.11.
  -/)
  (proof := /-- Observability in $N$ steps gives $\operatorname{rank}\mathcal{O}_N = n$
    (\cref{thm:observableIn-iff-rank-obsMatrixN}), and $\mathcal{O}_N$ (\cref{def:obsMatrixN})
    has $Np$ rows, so $n \le Np$. If $p \le 1$ then $Np \le N < n$, a contradiction. -/)]
theorem dt_observable_lt_imp (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (N : ℕ) (hN : N < n) (h : ObservableIn A C N) :
    1 < p := by
  by_contra hp
  push Not at hp
  have hr := (rank_eq_iff_mulVec _).2 ((observableIn_iff_ker A C N).1 h)
  have hle := rank_le_card_height (obsMatrixN A C N)
  rw [hr, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hle
  nlinarith

/-- `x(t+1) = Ax(t)`, `y(t) = Cx(t)` is reconstructible in `N` steps (`ReconstructibleIn`) iff the
null space of the `N`-step observability matrix `𝒪_N` (`obsMatrixN`) is contained in that of
`Aᴺ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 14.11. -/
@[blueprint "thm:dt-reconstructible-iff"
  (title := "Discrete time: reconstructibility in N steps")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$ and
    $N \in \mathbb{N}$. The system $x(t+1) = Ax(t)$, $y(t) = Cx(t)$ is reconstructible in $N$
    steps (\cref{def:reconstructibleIn}) if and only if
    \[
    \mathcal{N}(\mathcal{O}_N) \subseteq \mathcal{N}(A^N) ,
    \]
    where $\mathcal{O}_N$ is the $N$-step observability matrix (\cref{def:obsMatrixN}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~14.11.
  -/)
  (proof := /-- $\mathcal{O}_N x = 0$ says $CA^kx = 0$ for every $k < N$. Two initial states have
    the same samples $y(0), \dots, y(N-1)$ exactly when their difference lies in
    $\mathcal{N}(\mathcal{O}_N)$, so $A^Nx(0)$ is determined by the samples if and only if
    $A^N$ vanishes on $\mathcal{N}(\mathcal{O}_N)$. -/)]
theorem dt_reconstructible_iff (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (N : ℕ) :
    ReconstructibleIn A C N ↔
      LinearMap.ker (obsMatrixN A C N).mulVecLin ≤ LinearMap.ker (A ^ N).mulVecLin := by
  constructor
  · intro h x hx
    simp only [LinearMap.mem_ker, mulVecLin_apply, obsMatrixN_mulVec_eq_zero_iff] at hx ⊢
    have := h x 0 fun t ht => by rw [hx t ht]; simp
    simpa using this
  · intro h x x' hx
    have hd : x - x' ∈ LinearMap.ker (obsMatrixN A C N).mulVecLin := by
      simp only [LinearMap.mem_ker, mulVecLin_apply, obsMatrixN_mulVec_eq_zero_iff]
      exact fun t ht => by rw [mulVec_sub, mulVec_sub, hx t ht, sub_self]
    have := h hd
    simp only [LinearMap.mem_ker, mulVecLin_apply, mulVec_sub, sub_eq_zero] at this
    exact this

/-- Helper (no book label, l14:thm:modal): for `J` in Jordan form, `(μI - J)v = 0` iff `v`
vanishes off the first columns of the Jordan blocks for `μ`. -/
lemma smul_one_sub_mulVec_eq_zero_iff_of_isJordanForm {J : Matrix (Fin n) (Fin n) ℂ} (hJ :
    IsJordanForm J)
    (μ : ℂ) (v : Fin n → ℂ) :
    (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - J) *ᵥ v = 0 ↔
      ∀ j ∉ jordanFirstCols J μ, v j = 0 := by
  have hN : ∀ i j : Fin n, (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - J) i j =
      (if i = j then μ else 0) - J i j := fun i j => by
    simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
  have memF : ∀ j, j ∈ jordanFirstCols J μ ↔
      J j j = μ ∧ ∀ i : Fin n, (j : ℕ) = (i : ℕ) + 1 → J i j = 0 := fun j => by
    simp [jordanFirstCols]
  constructor
  · intro h
    have hrow : ∀ i, ∑ k, ((if i = k then μ else 0) - J i k) * v k = 0 := fun i => by
      have := congrFun h i
      simpa [mulVec, dotProduct, hN] using this
    suffices H : ∀ d : ℕ, ∀ j : Fin n, n - (j : ℕ) = d → j ∉ jordanFirstCols J μ → v j = 0 from
      fun j hj => H _ j rfl hj
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
    intro j hjd hj
    rw [memF] at hj
    by_cases hjj : J j j = μ
    · push Not at hj
      obtain ⟨i, hi, hJij⟩ := hj hjj
      have h1 : J i j = 1 ∧ J i i = J j j := (hJ.2 i j hi).resolve_left hJij
      have hij : i ≠ j := fun e => by subst e; omega
      have hc := hrow i
      rw [Finset.sum_eq_single j] at hc
      · simpa [hij, h1.1] using hc
      · intro k _ hkj
        by_cases hki : k = i
        · subst hki; simp [h1.2, hjj]
        · have h2 : (k : ℕ) ≠ i := fun e => hki (Fin.ext e)
          have h3 : (k : ℕ) ≠ i + 1 := fun e => hkj (Fin.ext (by omega))
          simp [Ne.symm hki, hJ.1 i k h2 h3]
      · simp
    · have hc := hrow j
      rw [Finset.sum_eq_single j] at hc
      · simp only [ite_true] at hc
        rcases mul_eq_zero.1 hc with h | h
        · exact absurd (sub_eq_zero.1 h).symm hjj
        · exact h
      · intro k _ hkj
        have hne : (k : ℕ) ≠ j := fun e => hkj (Fin.ext e)
        by_cases hk1 : (k : ℕ) = j + 1
        · rcases hJ.2 j k hk1 with h0 | ⟨_, hkk⟩
          · simp [Ne.symm hkj, h0]
          · have hkF : k ∉ jordanFirstCols J μ := by
              rw [memF]; rintro ⟨hk, -⟩; exact hjj (by rw [hkk]; exact hk)
            have := k.isLt
            rw [ih (n - k) (by omega) k rfl hkF, mul_zero]
        · simp [Ne.symm hkj, hJ.1 j k hne hk1]
      · simp
  · intro h
    ext i
    simp only [mulVec, dotProduct, Pi.zero_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j ∈ jordanFirstCols J μ
    · rw [memF] at hj
      rw [hN]
      by_cases hij : i = j
      · subst hij; simp [hj.1]
      · by_cases hj1 : (j : ℕ) = (i : ℕ) + 1
        · simp [hij, hj.2 i hj1]
        · have hne : (j : ℕ) ≠ i := fun e => hij (Fin.ext e.symm)
          simp [hij, hJ.1 i j hne hj1]
    · rw [h j hj, mul_zero]

/-- Helper (no book label, l14:thm:modal): for `J` in Jordan form,
`rank (μI - J) + |first columns for μ| = n`. -/
lemma rank_smul_one_sub_add_card_jordanFirstCols {J : Matrix (Fin n) (Fin n) ℂ} (hJ : IsJordanForm
    J)
    (μ : ℂ) :
    (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - J).rank + (jordanFirstCols J μ).card = n := by
  have := rank_add_card_eq_of_vecMul_eq_zero_iff (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - J)ᵀ
    (0 : Matrix (Fin n) (Fin 0) ℂ) (jordanFirstCols J μ) fun η => by
      rw [vecMul_transpose, smul_one_sub_mulVec_eq_zero_iff_of_isJordanForm hJ, vecMul_zero]
      simp
  rw [rank_transpose] at this
  rw [this]
  simp

/-- For `J = M⁻¹AM` in Jordan form, the number of Jordan blocks of `J` for `μ` (counted by their
first columns) is the geometric multiplicity `dim 𝒩(μI - A)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 14.9. -/
@[blueprint "thm:card-jordanFirstCols-eq-finrank-ker"
  (title := "Modal test: the number of Jordan blocks, by first columns")
  (latexEnv := "lemma")
  (statement := /-- Let $A, M \in \mathbb{C}^{n\times n}$ with $M$ invertible and
    $J = M^{-1}AM$ in Jordan form (\cref{def:isJordanForm}), and let $\mu \in \mathbb{C}$. The
    number of first columns of Jordan blocks of $J$ for $\mu$ (\cref{def:jordanFirstCols}), that
    is, the number of Jordan blocks for $\mu$, equals $\dim_{\mathbb{C}} \mathcal N(\mu I - A)$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~14.9.
  -/)
  (proof := /-- In $\mu I - J$ the columns of blocks for other eigenvalues and all but the first
    column of each $\mu$-block have private pivot rows, while the first columns of the
    $\mu$-blocks are zero. So $\operatorname{rank}(\mu I - J) = n - L$ with $L$ the number of
    $\mu$-blocks. Similarity preserves rank, $\operatorname{rank}(\mu I - A) = n - L$, and by
    rank--nullity $\dim \mathcal N(\mu I - A) = L$. -/)]
lemma card_jordanFirstCols_eq_finrank_ker (A M : Matrix (Fin n) (Fin n) ℂ) (hM : IsUnit M.det)
    (hJ : IsJordanForm (M⁻¹ * A * M)) (μ : ℂ) :
    (jordanFirstCols (M⁻¹ * A * M) μ).card =
      Module.finrank ℂ (LinearMap.ker (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - A).mulVecLin) := by
  have h1 := rank_smul_one_sub_add_card_jordanFirstCols hJ μ
  have h2 := rank_add_finrank_ker_mulVecLin (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - A)
  rw [rank_smul_one_sub_conj A M hM μ] at h1
  omega

/-- Helper (no book label, l14:thm:modal): for `J` in Jordan form,
`rank [μI - J; Y] + |F| = n + rank Y_F`, `F` the first columns of the blocks for `μ`. -/
lemma rank_fromRows_add_card_jordanFirstCols {J : Matrix (Fin n) (Fin n) ℂ} (hJ : IsJordanForm J)
    (μ : ℂ)
    (Y : Matrix (Fin p) (Fin n) ℂ) :
    (fromRows (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - J) Y).rank + (jordanFirstCols J μ).card =
      n + (Y.submatrix id (fun j : jordanFirstCols J μ => (j : Fin n))).rank := by
  have := rank_add_card_eq_of_vecMul_eq_zero_iff (fromRows (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - J)
      Y)ᵀ Yᵀ
    (jordanFirstCols J μ) fun η => by
      rw [vecMul_transpose, vecMul_transpose, fromRows_mulVec,
        ← smul_one_sub_mulVec_eq_zero_iff_of_isJordanForm hJ]
      constructor
      · intro h
        exact ⟨funext fun j => congrFun h (Sum.inl j), funext fun j => congrFun h (Sum.inr j)⟩
      · rintro ⟨h1, h2⟩
        funext j
        rcases j with j | j
        · exact congrFun h1 j
        · exact congrFun h2 j
  rwa [rank_transpose, ← transpose_submatrix, rank_transpose] at this

/-- Helper (no book label, l14:thm:modal): similarity does not change `rank [μI - A; C]`
(with `C ↦ CM`). -/
lemma rank_fromRows_smul_one_sub_conj (A M : Matrix (Fin n) (Fin n) ℂ)
    (C : Matrix (Fin p) (Fin n) ℂ) (hM : IsUnit M.det) (μ : ℂ) :
    (fromRows (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - M⁻¹ * A * M) (C * M)).rank =
      (fromRows (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - A) C).rank := by
  have e : fromRows (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - M⁻¹ * A * M) (C * M) =
      fromBlocks M⁻¹ 0 0 (1 : Matrix (Fin p) (Fin p) ℂ) *
        fromRows (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - A) C * M := by
    rw [fromBlocks_mul_fromRows, fromRows_mul, ← conj_smul_one_sub A M hM μ]
    simp [Matrix.mul_assoc]
  have hdet : IsUnit (fromBlocks M⁻¹ 0 0 (1 : Matrix (Fin p) (Fin p) ℂ)).det := by
    rw [det_fromBlocks_zero₂₁, det_one, mul_one]; exact isUnit_nonsing_inv_det M hM
  rw [e, rank_mul_eq_left_of_isUnit_det _ _ hM, rank_mul_eq_right_of_isUnit_det _ _ hdet]

/-- Modal test for one eigenvalue: for a Jordan form `J = M⁻¹AM` and `Ĉ = CM`,
`rank [μI - A; C] = n` iff the columns of `Ĉ` at the first columns of the Jordan blocks for `μ`
are linearly independent.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 14.9. -/
@[blueprint "thm:rank-fromRows-eq-iff-linearIndependent-jordanFirstCols"
  (title := "Modal test for one eigenvalue (observability)")
  (latexEnv := "lemma")
  (statement := /-- Let $A, M \in \mathbb{C}^{n\times n}$ with $M$ invertible and
    $J = M^{-1}AM$ in Jordan form (\cref{def:isJordanForm}), let
    $C \in \mathbb{C}^{p\times n}$, $\hat C = CM$, and $\mu \in \mathbb{C}$. Then
    \[
    \operatorname{rank}\begin{bmatrix}\mu I - A\\ C\end{bmatrix} = n
    \]
    if and only if the columns of $\hat C$ at the first columns of the Jordan blocks of $J$ for
    $\mu$ (\cref{def:jordanFirstCols}) are linearly independent.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~14.9.
  -/)
  (proof := /-- $\begin{bmatrix}\mu I - J\\ \hat C\end{bmatrix} = \operatorname{diag}(M^{-1}, I)
    \begin{bmatrix}\mu I - A\\ C\end{bmatrix} M$ has the same rank as
    $\begin{bmatrix}\mu I - A\\ C\end{bmatrix}$. Counting columns block by block (every column
    other than the first columns of the $\mu$-blocks owns a pivot row of $\mu I - J$),
    $\operatorname{rank}\begin{bmatrix}\mu I - J\\ \hat C\end{bmatrix} + L
    = n + \operatorname{rank}\hat C_\mu$, with $L$ the number of $\mu$-blocks and $\hat C_\mu$
    the $L$ selected columns. So the rank is $n$ exactly when
    $\operatorname{rank}\hat C_\mu = L$, that is, when those columns are linearly
    independent. -/)]
lemma rank_fromRows_eq_iff_linearIndependent_jordanFirstCols (A M : Matrix (Fin n) (Fin n) ℂ)
    (C : Matrix (Fin p) (Fin n) ℂ) (hM : IsUnit M.det) (hJ : IsJordanForm (M⁻¹ * A * M)) (μ : ℂ) :
    (fromRows (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - A) C).rank = n ↔
      LinearIndependent ℂ
        (fun j : jordanFirstCols (M⁻¹ * A * M) μ => (C * M)ᵀ (j : Fin n)) := by
  have h := rank_fromRows_add_card_jordanFirstCols hJ μ (C * M)
  have hle := rank_le_card_height
    ((C * M)ᵀ.submatrix (fun j : jordanFirstCols (M⁻¹ * A * M) μ => (j : Fin n)) id)
  rw [Fintype.card_coe, ← transpose_submatrix, rank_transpose] at hle
  rw [rank_fromRows_smul_one_sub_conj A M C hM μ] at h
  rw [linearIndependent_rows_iff_rank_submatrix, ← transpose_submatrix, rank_transpose]
  omega

/-- Modal test: for a Jordan form `J = M⁻¹AM` (over `ℂ`), `Ĉ = CM` and `T > 0`, `ẋ = Ax`, `y = Cx`
is observable on `[0, T]` iff for every eigenvalue `ν ∈ σ(A)` the columns of `Ĉ` at the first
columns of the Jordan blocks for `ν` are linearly independent.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 14.9. -/
@[blueprint "thm:observableOn-iff-linearIndependent-jordanFirstCols"
  (title := "Modal test (observability)")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $C \in \mathbb{R}^{p\times n}$, read
    as complex matrices (\cref{def:matrix-complexify}), let $M \in \mathbb{C}^{n\times n}$ be
    invertible with $J = M^{-1}AM$ in Jordan form (\cref{def:isJordanForm}), let
    $\hat C = CM$, and let $T > 0$. The system $\dot x = Ax$, $y = Cx$ is observable on
    $[0, T]$ (\cref{def:observableOn}) if and only if, for every $\nu \in \sigma(A)$, the
    columns of $\hat C$ at the first columns of the Jordan blocks of $J$ for $\nu$
    (\cref{def:jordanFirstCols}) are linearly independent.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~14.9.
  -/)
  (proof := /-- Combine the PBH rank test at the eigenvalues
    (\cref{thm:observableOn-iff-pbh-rank}) with the modal test for one eigenvalue
    (\cref{thm:rank-fromRows-eq-iff-linearIndependent-jordanFirstCols}). -/)]
lemma observableOn_iff_linearIndependent_jordanFirstCols (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (M : Matrix (Fin n) (Fin n) ℂ) (hM : IsUnit M.det)
    (hJ : IsJordanForm (M⁻¹ * complexify A * M)) {T : ℝ} (hT : 0 < T) :
    ObservableOn A C T ↔
      ∀ ν ∈ spectrum ℂ (complexify A), LinearIndependent ℂ
        (fun j : jordanFirstCols (M⁻¹ * complexify A * M) ν => (complexify C * M)ᵀ (j : Fin n)) :=
            by
  rw [(pbh_rank_obs A C T hT).2]
  exact forall₂_congr fun ν _ => rank_fromRows_eq_iff_linearIndependent_jordanFirstCols (complexify
      A) M
      (complexify C) hM hJ ν

/-- `l14:thm:modal` Let `J = M⁻¹AM` be a Jordan form of `A` (over `ℂ`), `Ĉ = CM`, `λ` an
eigenvalue of `A` of geometric multiplicity `g`, and `Ĉ_λ` the columns of `Ĉ` at the first
columns of the Jordan blocks of `J` for `λ`. Then `J` has exactly `g` blocks for `λ`,
`rank [λI - J; Ĉ] = (n - g) + rank Ĉ_λ`, the mode `λ` is observable iff the columns of `Ĉ_λ`
are linearly independent, and the system is observable iff this holds for every `λ ∈ σ(A)`.
DECISION: Jordan form = `IsJordanForm`; first columns = `jordanFirstCols`;
`g = dim 𝓝(λI - A)` over `ℂ`; "the mode `λ` is observable" is `rank [λI - A; C] = n`;
"observable" is `∀ T > 0, ObservableOn` (approved convention, dual). A column `j` of `Ĉ` is
`Ĉᵀ j`.
Uses `l04:thm:jordan` (Jordan canonical form, proved): the block count is its part (i), and the
rank count rests on the block structure (as Ch. 13's `modal_test`). -/
private theorem modal_test_obs (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℂ) (hM : IsUnit M.det) (hJ : IsJordanForm (M⁻¹ * complexify A * M))
    (μ : ℂ) (hμ : μ ∈ spectrum ℂ (complexify A)) :
    (jordanFirstCols (M⁻¹ * complexify A * M) μ).card =
      Module.finrank ℂ
        (LinearMap.ker (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A).mulVecLin) ∧
    (fromRows (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - M⁻¹ * complexify A * M) (complexify C *
        M)).rank =
      (n - Module.finrank ℂ
        (LinearMap.ker (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A).mulVecLin)) +
      ((complexify C * M).submatrix id
        (fun j : jordanFirstCols (M⁻¹ * complexify A * M) μ => (j : Fin n))).rank ∧
    ((fromRows (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify C)).rank = n ↔
      LinearIndependent ℂ
        (fun j : jordanFirstCols (M⁻¹ * complexify A * M) μ => (complexify C * M)ᵀ (j : Fin n))) ∧
    ((∀ T : ℝ, 0 < T → ObservableOn A C T) ↔
      ∀ ν ∈ spectrum ℂ (complexify A), LinearIndependent ℂ
        (fun j : jordanFirstCols (M⁻¹ * complexify A * M) ν => (complexify C * M)ᵀ (j : Fin n))) :=
            by
  -- the counts hold for every `μ`; membership in the spectrum is not needed
  have _ := hμ
  have hcard := card_jordanFirstCols_eq_finrank_ker (complexify A) M hM hJ μ
  refine ⟨hcard, ?_, rank_fromRows_eq_iff_linearIndependent_jordanFirstCols (complexify A) M
      (complexify C) hM hJ
      μ, ?_⟩
  · have h := rank_fromRows_add_card_jordanFirstCols hJ μ (complexify C * M)
    have hle := rank_le_card_height
      ((complexify C * M)ᵀ.submatrix (fun j : jordanFirstCols (M⁻¹ * complexify A * M) μ => (j :
          Fin n)) id)
    rw [Fintype.card_coe, ← transpose_submatrix, rank_transpose] at hle
    have hF := Finset.card_le_univ (jordanFirstCols (M⁻¹ * complexify A * M) μ)
    rw [Fintype.card_fin] at hF
    rw [← hcard]
    omega
  · constructor
    · intro H
      exact (observableOn_iff_linearIndependent_jordanFirstCols A C M hM hJ one_pos).1 (H 1 one_pos)
    · intro H T hT
      exact (observableOn_iff_linearIndependent_jordanFirstCols A C M hM hJ hT).2 H

/-- For `T > 0`, `ẋ = Ax`, `y = Cx` is observable on `[0, T]` iff for every invertible complex `M`
with `J = M⁻¹AM` in Jordan form and every eigenvalue `λ ∈ σ(A)`, the columns of `Ĉ = CM` at the
first columns of the Jordan blocks of `J` for `λ` (`jordanFirstCols`) are linearly independent.
This is condition (vi) of the main observability theorem; conditions (i)–(v) are
`observableOn_tfae`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 14.10. -/
@[blueprint "thm:observability-tfae-jordan"
  (title := "Observability through Jordan forms")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$ and
    $T > 0$, let $A_{\mathbb C}$, $C_{\mathbb C}$ be their complexifications
    (\cref{def:matrix-complexify}) and $\sigma(A)$ the spectrum of $A_{\mathbb C}$. Then
    $\dot x = Ax$, $y = Cx$ is observable on $[0, T]$ (\cref{def:observableOn}) if and only if
    for every invertible $M \in \mathbb{C}^{n\times n}$ such that $J = M^{-1}A_{\mathbb C}M$ is
    in Jordan form (\cref{def:isJordanForm}) and every $\lambda \in \sigma(A)$, the columns of
    $\hat C = C_{\mathbb C}M$ indexed by the first columns of the Jordan blocks of $J$ for
    $\lambda$ (\cref{def:jordanFirstCols}) are linearly independent over $\mathbb{C}$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~14.10, condition (vi).
  -/)
  (proof := /-- ($\Rightarrow$) For each such $M$, observability on $[0, T]$ gives the
    condition by the modal test (\cref{thm:observableOn-iff-linearIndependent-jordanFirstCols}).
    ($\Leftarrow$) A Jordan form $M^{-1}A_{\mathbb C}M$ exists (Jordan canonical form,
    Theorem~4.8), and the condition for that $M$ gives observability by the same modal
    test. -/)]
theorem observability_tfae_jordan (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (T : ℝ) (hT : 0 < T) :
    ObservableOn A C T ↔
      ∀ M : Matrix (Fin n) (Fin n) ℂ, IsUnit M.det → IsJordanForm (M⁻¹ * complexify A * M) →
        ∀ μ ∈ spectrum ℂ (complexify A), LinearIndependent ℂ
          (fun j : jordanFirstCols (M⁻¹ * complexify A * M) μ => (complexify C * M)ᵀ (j : Fin n))
              := by
  constructor
  · intro ho M hM hJ
    exact (observableOn_iff_linearIndependent_jordanFirstCols A C M hM hJ hT).1 ho
  · intro H
    obtain ⟨M, hM, hJ⟩ := exists_isJordanForm_conj (complexify A)
    exact (observableOn_iff_linearIndependent_jordanFirstCols A C M hM hJ hT).2 (H M hM hJ)

/-- `LTVObservableOn A C t₀ t₁`: the time-varying system `ẋ = A(t)x`, `y = C(t)x` is observable on
`[t₀, t₁]`, that is, `x(t₀)` is determined by the output `y(t) = C(t)Φ(t, t₀)x(t₀)`,
`t₀ ≤ t ≤ t₁`, where `Φ` is the state transition matrix (`stm`). Outputs that differ only at
finitely many instants are identified, as the book does after its definition: two initial states
whose outputs agree on `[t₀, t₁]` outside a finite set are equal. The piecewise continuity of
`A` and `C` is a hypothesis of each theorem.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 14.4. -/
@[blueprint "def:ltvObservableOn"
  (title := "Observability of a time-varying system")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$,
    $C : \mathbb{R} \to \mathbb{R}^{p\times n}$ and $t_0, t_1 \in \mathbb{R}$, and let $\Phi$
    be the state transition matrix of $A$ (\cref{def:stm}). The system $\dot x = A(t)x$,
    $y = C(t)x$ is \emph{observable on $[t_0, t_1]$} if for all $x, \hat x \in \mathbb{R}^n$:
    whenever there is a finite set $S \subset \mathbb{R}$ with
    \[
    C(t)\Phi(t, t_0)x = C(t)\Phi(t, t_0)\hat x
    \qquad \text{for every } t \in [t_0, t_1] \setminus S ,
    \]
    then $x = \hat x$. Outputs that differ only at finitely many instants are identified; the
    book's piecewise continuity of $A(\cdot)$ and $C(\cdot)$ is a hypothesis of the results.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~14.4.
  -/)]
def LTVObservableOn (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (C : ℝ → Matrix (Fin p) (Fin n) ℝ)
    (t₀ t₁ : ℝ) : Prop :=
  ∀ x x' : Fin n → ℝ,
    (∃ S : Finset ℝ, ∀ t ∈ Set.Icc t₀ t₁, t ∉ S →
      C t *ᵥ (stm A t t₀ *ᵥ x) = C t *ᵥ (stm A t t₀ *ᵥ x')) → x = x'

/-- The observability Gramian of a time-varying system,
`W_o(t₀, t₁) = ∫_{t₀}^{t₁} Φ(t, t₀)ᵀC(t)ᵀC(t)Φ(t, t₀) dt`, integrated entry by entry, with `Φ`
the state transition matrix (`stm`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 14.5. -/
@[blueprint "def:ltvObsGramian"
  (title := "Observability Gramian of a time-varying system")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$,
    $C : \mathbb{R} \to \mathbb{R}^{p\times n}$ and $t_0, t_1 \in \mathbb{R}$, and let $\Phi$
    be the state transition matrix of $A$ (\cref{def:stm}). The \emph{observability Gramian}
    of $\dot x = A(t)x$, $y = C(t)x$ on $[t_0, t_1]$ is the $n\times n$ matrix
    \[
    W_o(t_0, t_1) = \int_{t_0}^{t_1} \Phi(t, t_0)^{\mathsf T} C(t)^{\mathsf T} C(t)
    \Phi(t, t_0)\,dt ,
    \]
    integrated entry by entry.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~14.5.
  -/)]
noncomputable def ltvObsGramian (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (t₀ t₁ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∫ t in t₀..t₁, ((stm A t t₀)ᵀ * (C t)ᵀ * C t * stm A t t₀) i j

open Set in
/-- Helper (no book label, l14:thm:ltv): `t ↦ (Φ(t, t₀), C(t))` is piecewise continuous on
`[t₀, t₁]`. -/
theorem ltvObs_pwc_pair (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (C : ℝ → Matrix (Fin p) (Fin n) ℝ)
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (hA : IsPiecewiseContinuousOn (Icc t₀ t₁) A)
    (hC : IsPiecewiseContinuousOn (Icc t₀ t₁) C) :
    IsPiecewiseContinuousOn (Icc t₀ t₁) (fun t => (stm A t t₀, C t)) :=
  (isPiecewiseContinuousOn_of_continuousOn
    (stm_continuousOn_fst ordConnected_Icc hA ⟨le_rfl, ht⟩)).prodMk hC

open Set in
/-- Helper (no book label, l14:thm:ltv): `wᵀ𝓛_o^*y = ∫ (𝓛_o w)(t)ᵀy(t) dt`, with
`𝓛_o^*y = ∫ Φ(t, t₀)ᵀC(t)ᵀy(t) dt` and `(𝓛_o w)(t) = C(t)Φ(t, t₀)w`. -/
theorem ltvObs_dotProduct_integral (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hA : IsPiecewiseContinuousOn (Icc t₀ t₁) A) (hC : IsPiecewiseContinuousOn (Icc t₀ t₁) C)
    {y : ℝ → Fin p → ℝ} (hy : IsPiecewiseContinuousOn (Icc t₀ t₁) y) (w : Fin n → ℝ) :
    w ⬝ᵥ (∫ t in t₀..t₁, (stm A t t₀)ᵀ *ᵥ ((C t)ᵀ *ᵥ y t)) =
      ∫ t in t₀..t₁, (C t *ᵥ (stm A t t₀ *ᵥ w)) ⬝ᵥ y t := by
  have hp := (ltvObs_pwc_pair A C ht hA hC).prodMk hy
  rw [dotProduct_intervalIntegral w (hp.intervalIntegrable_vec ht
    (g := fun q : (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin p) (Fin n) ℝ) × (Fin p → ℝ) =>
      q.1.1ᵀ *ᵥ (q.1.2ᵀ *ᵥ q.2)) (by fun_prop))]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [dotProduct_stm_mulVec, transpose_transpose]

open Set in
/-- Helper (no book label, l14:thm:ltv): `W_o(t₀, t₁)x = ∫ Φ(t, t₀)ᵀC(t)ᵀC(t)Φ(t, t₀)x dt`
(`𝓛_o^*𝓛_o = W_o`). -/
theorem ltvObsGramian_mulVec (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hA : IsPiecewiseContinuousOn (Icc t₀ t₁) A) (hC : IsPiecewiseContinuousOn (Icc t₀ t₁) C)
    (x : Fin n → ℝ) :
    ltvObsGramian A C t₀ t₁ *ᵥ x =
      ∫ t in t₀..t₁, (stm A t t₀)ᵀ *ᵥ ((C t)ᵀ *ᵥ (C t *ᵥ (stm A t t₀ *ᵥ x))) := by
  have hp := ltvObs_pwc_pair A C ht hA hC
  ext i
  have hM : ∀ j, IntervalIntegrable
      (fun t => ((stm A t t₀)ᵀ * (C t)ᵀ * C t * stm A t t₀) i j) volume t₀ t₁ := fun j =>
    hp.intervalIntegrable_comp ht
      (g := fun q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin p) (Fin n) ℝ =>
        (q.1ᵀ * q.2ᵀ * q.2 * q.1) i j) (by fun_prop)
  calc (ltvObsGramian A C t₀ t₁ *ᵥ x) i
      = ∑ j, (∫ t in t₀..t₁, ((stm A t t₀)ᵀ * (C t)ᵀ * C t * stm A t t₀) i j) * x j := rfl
    _ = ∫ t in t₀..t₁, ∑ j, ((stm A t t₀)ᵀ * (C t)ᵀ * C t * stm A t t₀) i j * x j := by
      rw [intervalIntegral.integral_finsetSum fun j _ => (hM j).mul_const (x j)]
      simp only [intervalIntegral.integral_mul_const]
    _ = _ := by
      rw [intervalIntegral_eval (fun i => hp.intervalIntegrable_comp ht
        (g := fun q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin p) (Fin n) ℝ =>
          (q.1ᵀ *ᵥ (q.2ᵀ *ᵥ (q.2 *ᵥ (q.1 *ᵥ x)))) i) (by fun_prop))]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [mulVec_mulVec, Matrix.mul_assoc]
      rfl

open Set in
/-- Helper (no book label, l14:thm:ltv): `wᵀW_o(t₀, t₁)x = ∫ (C(t)Φ(t, t₀)w)ᵀC(t)Φ(t, t₀)x dt`. -/
theorem dotProduct_ltvObsGramian_mulVec (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hA : IsPiecewiseContinuousOn (Icc t₀ t₁) A) (hC : IsPiecewiseContinuousOn (Icc t₀ t₁) C)
    (w x : Fin n → ℝ) :
    w ⬝ᵥ (ltvObsGramian A C t₀ t₁ *ᵥ x) =
      ∫ t in t₀..t₁, (C t *ᵥ (stm A t t₀ *ᵥ w)) ⬝ᵥ (C t *ᵥ (stm A t t₀ *ᵥ x)) := by
  rw [ltvObsGramian_mulVec A C ht hA hC x]
  exact ltvObs_dotProduct_integral A C ht hA hC ((ltvObs_pwc_pair A C ht hA hC).comp
    (g := fun q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin p) (Fin n) ℝ => q.2 *ᵥ (q.1 *ᵥ x))
    (by fun_prop)) w

open Set in
/-- Helper (no book label, l14:thm:ltv): if `C(t)Φ(t, t₀)x = 0` on `[t₀, t₁]` except at finitely
many points then `W_o(t₀, t₁)x = 0`, and if `xᵀW_o(t₀, t₁)x = 0` then `C(t)Φ(t, t₀)x = 0` on
`[t₀, t₁]` except at finitely many points. -/
theorem ltvObsGramian_mulVec_eq_zero_iff (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (hA : IsPiecewiseContinuousOn (Icc t₀ t₁) A) (hC : IsPiecewiseContinuousOn (Icc t₀ t₁) C)
    (x : Fin n → ℝ) :
    (x ⬝ᵥ (ltvObsGramian A C t₀ t₁ *ᵥ x) = 0 →
      ∃ S : Finset ℝ, ∀ t ∈ Icc t₀ t₁, t ∉ S → C t *ᵥ (stm A t t₀ *ᵥ x) = 0) ∧
    ((∃ S : Finset ℝ, ∀ t ∈ Icc t₀ t₁, t ∉ S → C t *ᵥ (stm A t t₀ *ᵥ x) = 0) →
      ltvObsGramian A C t₀ t₁ *ᵥ x = 0) := by
  constructor
  · intro h
    rw [dotProduct_ltvObsGramian_mulVec A C ht.le hA hC] at h
    obtain ⟨S, hS⟩ := ((ltvObs_pwc_pair A C ht.le hA hC).comp
      (g := fun q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin p) (Fin n) ℝ =>
        (q.2 *ᵥ (q.1 *ᵥ x)) ⬝ᵥ (q.2 *ᵥ (q.1 *ᵥ x))) (by fun_prop)).eq_zero_of_integral_eq_zero
      ht (fun t _ => dotProduct_self_nonneg' _) h
    exact ⟨S, fun t htI htS => dotProduct_self_eq_zero.1 (hS t htI htS)⟩
  · rintro ⟨S, hS⟩
    set v := ltvObsGramian A C t₀ t₁ *ᵥ x
    have h : v ⬝ᵥ v = 0 := by
      conv_lhs => arg 2; rw [show v = ltvObsGramian A C t₀ t₁ *ᵥ x from rfl]
      rw [dotProduct_ltvObsGramian_mulVec A C ht.le hA hC]
      refine intervalIntegral_eq_zero_of_eq_zero_off_finset ht.le S fun t htI htS => ?_
      rw [hS t htI htS, dotProduct_zero]
    exact dotProduct_self_eq_zero.1 h

/-- Gramian test for a time-varying system: if `A` and `C` are piecewise continuous on
`[t₀, t₁]`, `t₀ < t₁`, then `ẋ = A(t)x`, `y = C(t)x` is observable on `[t₀, t₁]`
(`LTVObservableOn`) iff the observability Gramian `W_o(t₀, t₁)` (`ltvObsGramian`) is invertible.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 14.5. -/
@[blueprint "thm:ltvObservableOn-iff-ltvObsGramian"
  (title := "Gramian test for a time-varying system")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ and
    $C : \mathbb{R} \to \mathbb{R}^{p\times n}$ be piecewise continuous on $[t_0, t_1]$
    (\cref{def:isPiecewiseContinuousOn}), $t_0 < t_1$. The system $\dot x = A(t)x$,
    $y = C(t)x$ is observable on $[t_0, t_1]$ (\cref{def:ltvObservableOn}) if and only if its
    observability Gramian $W_o(t_0, t_1)$ (\cref{def:ltvObsGramian}) is invertible,
    $\det W_o(t_0, t_1) \ne 0$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~14.5.
  -/)
  (proof := /-- For $x \in \mathbb{R}^n$,
    $x^{\mathsf T} W_o(t_0, t_1)x = \int_{t_0}^{t_1}\lVert C(t)\Phi(t, t_0)x\rVert_2^2\,dt$, with a
    nonnegative piecewise continuous integrand. If $W_o(t_0, t_1)$ is singular, take $x \ne 0$
    with $W_o(t_0, t_1)x = 0$: the integral vanishes, so $C(t)\Phi(t, t_0)x = 0$ on
    $[t_0, t_1]$ outside finitely many points, and $x$ and $0$ have the same output; the system
    is not observable. Conversely, if the outputs of $x$ and $\hat x$ agree outside a finite set,
    the integrand for $x - \hat x$ vanishes outside that set, so $W_o(t_0, t_1)(x - \hat x)$ has
    zero square norm, and invertibility gives $x = \hat x$. -/)]
theorem ltvObservableOn_iff_ltvObsGramian (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (hA : IsPiecewiseContinuousOn (Set.Icc t₀ t₁) A)
    (hC : IsPiecewiseContinuousOn (Set.Icc t₀ t₁) C) :
    LTVObservableOn A C t₀ t₁ ↔ IsUnit (ltvObsGramian A C t₀ t₁).det := by
  constructor
  · intro ho
    by_contra hW
    have hdet : (ltvObsGramian A C t₀ t₁).det = 0 := by
      rwa [isUnit_iff_ne_zero, not_not] at hW
    obtain ⟨v, hv, hWv⟩ := exists_mulVec_eq_zero_iff.2 hdet
    obtain ⟨S, hS⟩ := (ltvObsGramian_mulVec_eq_zero_iff A C ht hA hC v).1
      (by rw [hWv, dotProduct_zero])
    exact hv (ho v 0 ⟨S, fun t htI htS => by rw [hS t htI htS, mulVec_zero, mulVec_zero]⟩)
  · rintro hW x x' ⟨S, hS⟩
    have h0 := (ltvObsGramian_mulVec_eq_zero_iff A C ht hA hC (x - x')).2
      ⟨S, fun t htI htS => by rw [mulVec_sub, mulVec_sub, hS t htI htS, sub_self]⟩
    have : x - x' = 0 := by
      rw [← one_mulVec (x - x'), ← nonsing_inv_mul _ hW, ← mulVec_mulVec, h0, mulVec_zero]
    exact sub_eq_zero.1 this

/-- `l14:thm:ltv` (part: reconstruction) If the system is observable on `[t₀, t₁]`, then
`x̂ = W_o(t₀, t₁)⁻¹ ∫_{t₀}^{t₁} Φ(t, t₀)ᵀC(t)ᵀy(t) dt` recovers `x(t₀)` from the output
`y(t) = C(t)Φ(t, t₀)x(t₀)`, and for any record `y` (not necessarily produced by the system) it is
the least-squares reconstruction: the unique minimizer over `x` of
`∫_{t₀}^{t₁} ‖y(t) - C(t)Φ(t, t₀)x‖₂² dt`.
DECISION: records are piecewise continuous on `[t₀, t₁]` (as the outputs are); `‖·‖₂²` is a dot
product; "unique minimizer" as in `lsq_reconstruct` (l14:thm:reconstruct): `J(x̂) ≤ J(x)` for every
`x`, and `J(x) = J(x̂)` only for `x = x̂`. -/
private theorem ltv_reconstruct (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (C : ℝ → Matrix (Fin p) (Fin n)
    ℝ)
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) (hA : IsPiecewiseContinuousOn (Set.Icc t₀ t₁) A)
    (hC : IsPiecewiseContinuousOn (Set.Icc t₀ t₁) C) (ho : LTVObservableOn A C t₀ t₁) :
    let xh : (ℝ → Fin p → ℝ) → Fin n → ℝ := fun y =>
      (ltvObsGramian A C t₀ t₁)⁻¹ *ᵥ ∫ t in t₀..t₁, (stm A t t₀)ᵀ *ᵥ ((C t)ᵀ *ᵥ y t)
    (∀ x₀ : Fin n → ℝ, xh (fun t => C t *ᵥ (stm A t t₀ *ᵥ x₀)) = x₀) ∧
    ∀ y : ℝ → Fin p → ℝ, IsPiecewiseContinuousOn (Set.Icc t₀ t₁) y →
      let J : (Fin n → ℝ) → ℝ := fun x =>
        ∫ t in t₀..t₁, (y t - C t *ᵥ (stm A t t₀ *ᵥ x)) ⬝ᵥ (y t - C t *ᵥ (stm A t t₀ *ᵥ x))
      (∀ x : Fin n → ℝ, J (xh y) ≤ J x) ∧ ∀ x : Fin n → ℝ, J x = J (xh y) → x = xh y := by
  intro xh
  have hW := (ltvObservableOn_iff_ltvObsGramian A C ht hA hC).1 ho
  set W := ltvObsGramian A C t₀ t₁ with hWdef
  have hp := ltvObs_pwc_pair A C ht.le hA hC
  have hG : ∀ x : Fin n → ℝ, IsPiecewiseContinuousOn (Set.Icc t₀ t₁)
      (fun t => C t *ᵥ (stm A t t₀ *ᵥ x)) := fun x => hp.comp
    (g := fun q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin p) (Fin n) ℝ => q.2 *ᵥ (q.1 *ᵥ x))
    (by fun_prop)
  refine ⟨fun x₀ => ?_, fun y hy => ?_⟩
  · change W⁻¹ *ᵥ (∫ t in t₀..t₁, (stm A t t₀)ᵀ *ᵥ ((C t)ᵀ *ᵥ (C t *ᵥ (stm A t t₀ *ᵥ x₀)))) = x₀
    rw [← ltvObsGramian_mulVec A C ht.le hA hC, mulVec_mulVec, nonsing_inv_mul _ hW, one_mulVec]
  intro J
  set r := ∫ t in t₀..t₁, (stm A t t₀)ᵀ *ᵥ ((C t)ᵀ *ᵥ y t) with hr
  have hxh : xh y = W⁻¹ *ᵥ r := rfl
  set a : ℝ → Fin p → ℝ := fun t => y t - C t *ᵥ (stm A t t₀ *ᵥ xh y) with ha
  have hpa : IsPiecewiseContinuousOn (Set.Icc t₀ t₁) a := (hy.prodMk (hG (xh y))).comp
    (g := fun q : (Fin p → ℝ) × (Fin p → ℝ) => q.1 - q.2) (by fun_prop)
  -- the residual is orthogonal to every output: `𝓛_o^* a = 0`
  have hra : ∫ t in t₀..t₁, (stm A t t₀)ᵀ *ᵥ ((C t)ᵀ *ᵥ a t) = 0 := by
    have i1 : IntervalIntegrable (fun t => (stm A t t₀)ᵀ *ᵥ ((C t)ᵀ *ᵥ y t)) volume t₀ t₁ :=
      (hp.prodMk hy).intervalIntegrable_vec ht.le
        (g := fun q : (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin p) (Fin n) ℝ) × (Fin p → ℝ) =>
          q.1.1ᵀ *ᵥ (q.1.2ᵀ *ᵥ q.2)) (by fun_prop)
    have i2 : IntervalIntegrable (fun t => (stm A t t₀)ᵀ *ᵥ ((C t)ᵀ *ᵥ
        (C t *ᵥ (stm A t t₀ *ᵥ xh y)))) volume t₀ t₁ :=
      hp.intervalIntegrable_vec ht.le
        (g := fun q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin p) (Fin n) ℝ =>
          q.1ᵀ *ᵥ (q.2ᵀ *ᵥ (q.2 *ᵥ (q.1 *ᵥ xh y)))) (by fun_prop)
    simp only [ha, mulVec_sub]
    rw [intervalIntegral.integral_sub i1 i2, ← ltvObsGramian_mulVec A C ht.le hA hC, hxh,
      mulVec_mulVec, mul_nonsing_inv _ hW, one_mulVec, sub_self]
  -- `J(x) = J(x̂) + ∫ ‖C(t)Φ(t, t₀)(x - x̂)‖²`
  have hJ : ∀ x, J x = J (xh y) + ∫ t in t₀..t₁,
      (C t *ᵥ (stm A t t₀ *ᵥ (x - xh y))) ⬝ᵥ (C t *ᵥ (stm A t t₀ *ᵥ (x - xh y))) := by
    intro x
    have e : ∀ t, y t - C t *ᵥ (stm A t t₀ *ᵥ x) = a t - C t *ᵥ (stm A t t₀ *ᵥ (x - xh y)) := by
      intro t; simp only [ha, mulVec_sub]; abel
    have hcross : ∫ t in t₀..t₁, (C t *ᵥ (stm A t t₀ *ᵥ (x - xh y))) ⬝ᵥ a t = 0 := by
      rw [← ltvObs_dotProduct_integral A C ht.le hA hC hpa, hra, dotProduct_zero]
    change (∫ t in t₀..t₁, (y t - C t *ᵥ (stm A t t₀ *ᵥ x)) ⬝ᵥ (y t - C t *ᵥ (stm A t t₀ *ᵥ x))) =
      (∫ t in t₀..t₁, a t ⬝ᵥ a t) + _
    simp only [e]
    rw [intervalIntegral_dotProduct_sub_self ht.le hpa (hG _), hcross]
    ring
  have hnn : ∀ x, 0 ≤ ∫ t in t₀..t₁,
      (C t *ᵥ (stm A t t₀ *ᵥ (x - xh y))) ⬝ᵥ (C t *ᵥ (stm A t t₀ *ᵥ (x - xh y))) := fun x =>
    intervalIntegral.integral_nonneg ht.le fun t _ => dotProduct_self_nonneg' _
  refine ⟨fun x => by rw [hJ x]; linarith [hnn x], fun x hx => ?_⟩
  rw [hJ x, add_eq_left] at hx
  rw [← dotProduct_ltvObsGramian_mulVec A C ht.le hA hC] at hx
  obtain ⟨S, hS⟩ := (ltvObsGramian_mulVec_eq_zero_iff A C ht hA hC _).1 hx
  exact ho x (xh y) ⟨S, fun t htI htS => by
    have := hS t htI htS
    rwa [mulVec_sub, mulVec_sub, sub_eq_zero] at this⟩

/-- If `A` and `C` are piecewise continuous on `[t₀, t₁]`, `t₀ < t₁`, then `ẋ = A(t)x`,
`y = C(t)x` is observable on `[t₀, t₁]` (`LTVObservableOn`) iff it is reconstructible there: two
initial states whose outputs agree on `[t₀, t₁]` outside a finite set have the same final state
`x(t₁) = Φ(t₁, t₀)x(t₀)`. That a solution has `x(t) = Φ(t, t₀)x(t₀)` is ControlLib's
`ltvSolution_eq_stm_mulVec`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 14.5. -/
@[blueprint "thm:ltvObservableOn-iff-reconstructible"
  (title := "Observability and reconstructibility of a time-varying system")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ and
    $C : \mathbb{R} \to \mathbb{R}^{p\times n}$ be piecewise continuous on $[t_0, t_1]$
    (\cref{def:isPiecewiseContinuousOn}), $t_0 < t_1$, and let $\Phi$ be the state transition
    matrix of $A$ (\cref{def:stm}). The system $\dot x = A(t)x$, $y = C(t)x$ is observable on
    $[t_0, t_1]$ (\cref{def:ltvObservableOn}) if and only if for all
    $x, \hat x \in \mathbb{R}^n$: whenever there is a finite set $S \subset \mathbb{R}$ with
    $C(t)\Phi(t, t_0)x = C(t)\Phi(t, t_0)\hat x$ for every $t \in [t_0, t_1] \setminus S$, then
    \[
    \Phi(t_1, t_0)x = \Phi(t_1, t_0)\hat x .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~14.5.
  -/)
  (proof := /-- Equal initial states have equal final states. Conversely
    $\Phi(t_0, t_1)\Phi(t_1, t_0) = I$, so $\Phi(t_1, t_0)x = \Phi(t_1, t_0)\hat x$ gives
    $x = \hat x$. -/)]
theorem ltvObservableOn_iff_reconstructible (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (hA : IsPiecewiseContinuousOn (Set.Icc t₀ t₁) A)
    (hC : IsPiecewiseContinuousOn (Set.Icc t₀ t₁) C) :
    LTVObservableOn A C t₀ t₁ ↔
      ∀ x x' : Fin n → ℝ,
        (∃ S : Finset ℝ, ∀ t ∈ Set.Icc t₀ t₁, t ∉ S →
          C t *ᵥ (stm A t t₀ *ᵥ x) = C t *ᵥ (stm A t t₀ *ᵥ x')) →
        stm A t₁ t₀ *ᵥ x = stm A t₁ t₀ *ᵥ x' := by
  have _ := hC
  have h01 : stm A t₀ t₁ * stm A t₁ t₀ = 1 := by
    rw [stm_mul_stm Set.ordConnected_Icc hA ⟨le_rfl, ht.le⟩ ⟨ht.le, le_rfl⟩ ⟨le_rfl, ht.le⟩,
      stm_self]
  constructor
  · intro ho x x' h
    rw [ho x x' h]
  · intro h x x' hxx
    have := congrArg (fun v => stm A t₀ t₁ *ᵥ v) (h x x' hxx)
    simpa only [mulVec_mulVec, h01, one_mulVec] using this

end S10

/-! ## From `Structure/Duality.lean` -/

section S11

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

/-- `l14:pro:adjointdual` With `L̃_r` the reachability operator of `(Aᵀ, Cᵀ)` (approved
`reachOp Aᵀ Cᵀ T`) and `𝒥` the time reversal `(𝒥v)(t) = v(T - t)`: `𝒥` is an isometry of
`𝒰_T` with `𝒥^* = 𝒥⁻¹ = 𝒥`, `𝒴_T ⊆ 𝒰_T`, and `𝒥` maps `𝒴_T` onto itself; `L̃_r^* = 𝒥𝓛_o`, i.e.
`(L̃_r^* z)(t) = Ce^{A(T-t)}z` is the adjoint of `L̃_r` (`⟨L̃_r v, z⟩ = ∫₀ᵀ vᵀ L̃_r^* z`);
consequently `𝓝(𝓛_o) = 𝓝(L̃_r^*) = 𝓡(L̃_r)^⊥`, and `𝓛_o` is
injective iff `L̃_r` is surjective.
DECISION: `𝒰_T` is `Admissible T` (approved); `𝒴_T` is `ContinuousOn · (Set.Icc 0 T)`;
`L̃_r^*` is the approved `reachAdj Aᵀ Cᵀ T`, and `L̃_r^* = 𝒥𝓛_o` is stated pointwise; `𝓝(L̃_r^*)`
is up to a.e. equality on `(0, T]` (approved convention); `𝓡(L̃_r)` is the image of `𝒰_T`.
DECISION: "isometry" is preservation of `∫₀ᵀ vᵀw`; "`𝒥^* = 𝒥`" is `⟨𝒥v, w⟩ = ⟨v, 𝒥w⟩`. -/
private theorem adjoint_duality (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (T : ℝ) (hT : 0 < T) :
    let Jr : (ℝ → Fin p → ℝ) → ℝ → Fin p → ℝ := fun v t => v (T - t)
    (∀ v : ℝ → Fin p → ℝ, Admissible T v → Admissible T (Jr v)) ∧
    (∀ v w : ℝ → Fin p → ℝ, Admissible T v → Admissible T w →
      ∫ t in (0)..T, Jr v t ⬝ᵥ Jr w t = ∫ t in (0)..T, v t ⬝ᵥ w t) ∧
    (∀ v : ℝ → Fin p → ℝ, Jr (Jr v) = v) ∧
    (∀ v w : ℝ → Fin p → ℝ, Admissible T v → Admissible T w →
      ∫ t in (0)..T, Jr v t ⬝ᵥ w t = ∫ t in (0)..T, v t ⬝ᵥ Jr w t) ∧
    (∀ y : ℝ → Fin p → ℝ, ContinuousOn y (Set.Icc 0 T) → Admissible T y) ∧
    (∀ y : ℝ → Fin p → ℝ, ContinuousOn y (Set.Icc 0 T) → ContinuousOn (Jr y) (Set.Icc 0 T)) ∧
    (∀ y : ℝ → Fin p → ℝ, ContinuousOn y (Set.Icc 0 T) →
      ∃ w : ℝ → Fin p → ℝ, ContinuousOn w (Set.Icc 0 T) ∧ Jr w = y) ∧
    (∀ v : ℝ → Fin p → ℝ, Admissible T v → ∀ z : Fin n → ℝ,
      reachOp Aᵀ Cᵀ T v ⬝ᵥ z = ∫ t in (0)..T, v t ⬝ᵥ reachAdj Aᵀ Cᵀ T z t) ∧
    (∀ (z : Fin n → ℝ) (t : ℝ), reachAdj Aᵀ Cᵀ T z t = Jr (obsOp A C z) t) ∧
    (∀ (z : Fin n → ℝ) (t : ℝ), reachAdj Aᵀ Cᵀ T z t = C *ᵥ (NormedSpace.exp (((T - t) : ℝ) • A) *ᵥ
        z)) ∧
    {x : Fin n → ℝ | ∀ t ∈ Set.Icc 0 T, obsOp A C x t = 0} =
      {z | reachAdj Aᵀ Cᵀ T z =ᵐ[volume.restrict (Set.Ioc 0 T)] 0} ∧
    {z : Fin n → ℝ | reachAdj Aᵀ Cᵀ T z =ᵐ[volume.restrict (Set.Ioc 0 T)] 0} =
      {z | ∀ x ∈ {x : Fin n → ℝ | ∃ v, Admissible T v ∧ reachOp Aᵀ Cᵀ T v = x}, x ⬝ᵥ z = 0} ∧
    ((∀ x : Fin n → ℝ, (∀ t ∈ Set.Icc 0 T, obsOp A C x t = 0) → x = 0) ↔
      {x : Fin n → ℝ | ∃ v, Admissible T v ∧ reachOp Aᵀ Cᵀ T v = x} = Set.univ) := by
  intro Jr
  have hJJ : ∀ v : ℝ → Fin p → ℝ, Jr (Jr v) = v := fun v => by
    funext t
    simp only [Jr, sub_sub_cancel]
  have hJc : ∀ y : ℝ → Fin p → ℝ, ContinuousOn y (Set.Icc 0 T) →
      ContinuousOn (Jr y) (Set.Icc 0 T) := fun y hy =>
    hy.comp (continuous_const.sub continuous_id).continuousOn fun t ht =>
      ⟨sub_nonneg.2 ht.2, by linarith [ht.1]⟩
  have hRA : ∀ (z : Fin n → ℝ) (t : ℝ), reachAdj Aᵀ Cᵀ T z t = C *ᵥ (NormedSpace.exp (((T - t) : ℝ)
      • A) *ᵥ z) :=
    fun z t => by simp only [reachAdj, transpose_transpose, expm_transpose]
  have hN : {x : Fin n → ℝ | ∀ t ∈ Set.Icc 0 T, obsOp A C x t = 0} =
      {z | reachAdj Aᵀ Cᵀ T z =ᵐ[volume.restrict (Set.Ioc 0 T)] 0} := by
    ext z
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_
      rw [hRA]
      exact h (T - t) ⟨sub_nonneg.2 ht.2, by linarith [ht.1]⟩
    · intro h s hs
      have hc : Continuous (reachAdj Aᵀ Cᵀ T z) := continuous_reachAdj _ _ T z
      rw [Measure.restrict_congr_set Ioc_ae_eq_Icc] at h
      have := Measure.eqOn_Icc_of_ae_eq volume hT.ne h hc.continuousOn continuousOn_const
        (show T - s ∈ Set.Icc 0 T from ⟨sub_nonneg.2 hs.2, by linarith [hs.1]⟩)
      rw [hRA, sub_sub_cancel] at this
      exact this
  refine ⟨fun v hv => ?_, fun v w _ _ => ?_, hJJ, fun v w _ _ => ?_,
    fun y hy => admissible_of_continuousOn hy, hJc,
    fun y hy => ⟨Jr y, hJc y hy, hJJ y⟩, fun v hv z => reachOp_dot Aᵀ Cᵀ hT.le hv z,
    fun z t => by rw [hRA]; rfl, hRA, hN, ?_, ?_⟩
  · have hmp : MeasurePreserving (fun t : ℝ => T - t) (volume.restrict (Set.Ico 0 T))
        (volume.restrict (Set.Ioc 0 T)) := by
      have := ((volume : Measure ℝ).measurePreserving_sub_left T).restrict_preimage
        (measurableSet_Ioc (a := 0) (b := T))
      have hpre : (fun t : ℝ => T - t) ⁻¹' Set.Ioc 0 T = Set.Ico 0 T := by
        ext t
        simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_Ico]
        constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
      rwa [hpre] at this
    have := hv.comp_measurePreserving hmp
    unfold Admissible
    rwa [← Measure.restrict_congr_set Ico_ae_eq_Ioc]
  · have := intervalIntegral.integral_comp_sub_left (fun s => v s ⬝ᵥ w s) (a := 0) (b := T) T
    simpa only [sub_self, sub_zero] using this
  · have := intervalIntegral.integral_comp_sub_left (fun s => v s ⬝ᵥ w (T - s)) (a := 0)
      (b := T) T
    simp only [sub_self, sub_zero, sub_sub_cancel] at this
    exact this
  · rw [← hN, obsNull_eq_ker A C hT, obsGramian_eq_gramian]
    exact (gramian_test_parts Aᵀ Cᵀ T hT).2.2.1.symm
  · rw [((controllableOn_iff_reachOp_surjective Aᵀ Cᵀ T hT).1).symm,
      ← observableOn_iff_controllableOn A C hT, (observableOn_iff_injective A C T hT).2.2.1]
    constructor
    · intro h
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨h x, by rintro rfl t _; simp [obsOp]⟩
    · intro h x hx
      have : x ∈ ({0} : Set (Fin n → ℝ)) := h ▸ hx
      exact this

end S11

/-! ## From `Structure/CanonicalForms.lean` -/

section S12

open Matrix MeasureTheory intervalIntegral Filter Topology ProbabilityTheory
open scoped Matrix
variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The state matrix `A_o` of the observable canonical form: first column
`(-α_{n-1}, …, -α₁, -α₀)ᵀ`, ones on the superdiagonal, zeros elsewhere. It is not the transpose
of the companion matrix `Matrix.companion α` but its transpose conjugated by the reversal
permutation (`ocfA_eq_rev`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 14.9. -/
@[blueprint "def:ocfA"
  (title := "State matrix of the observable canonical form")
  (statement := /-- For $\alpha_0, \dots, \alpha_{n-1} \in \mathbb{R}$, the state matrix of the
    \emph{observable canonical form} is
    \[
    A_o = \begin{bmatrix}-\alpha_{n-1} & 1 & 0 & \cdots & 0\\
                -\alpha_{n-2} & 0 & 1 & \cdots & 0\\
                \vdots & \vdots & & \ddots & \vdots\\
                -\alpha_1 & 0 & 0 & \cdots & 1\\
                -\alpha_0 & 0 & 0 & \cdots & 0\end{bmatrix} \in \mathbb{R}^{n\times n} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~14.9.
  -/)]
def ocfA (α : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if (j : ℕ) = 0 then -α (Fin.rev i) else if (j : ℕ) = i + 1 then 1 else 0

/-- The output matrix `C_o = (1, 0, …, 0)` of the observable canonical form. It is the `C` of
ControlLib's `ContinuousLTI.companion α β₀`, by the same formula.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 14.9. -/
@[blueprint "def:ocfC"
  (title := "Output matrix of the observable canonical form")
  (statement := /-- The output matrix of the \emph{observable canonical form}
    (\cref{def:ocfA}) is
    \[
    C_o = \begin{bmatrix}1 & 0 & \cdots & 0\end{bmatrix} \in \mathbb{R}^{1\times n} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~14.9.
  -/)]
def ocfC : Matrix (Fin 1) (Fin n) ℝ :=
  Matrix.of fun _ j => if (j : ℕ) = 0 then 1 else 0

/-- `l13:pro:companion` The controllable canonical form `(A_c, B_c)` (`Matrix.companion`,
`ccfB`) with `β₀ ≠ 0` is controllable for every choice of `α₀, …, α_{n-1}`, and
`det 𝒞(A_c, B_c) = (-1)^{n(n-1)/2} β₀ⁿ`.
DECISION: `𝒞` (single input) is made square by reindexing columns `(k, 0) ↦ k`. -/
private theorem companion_controllable (α : Fin n → ℝ) (β₀ : ℝ) (hβ : β₀ ≠ 0) :
    (∀ T : ℝ, 0 < T → ControllableOn (Matrix.companion α) (ccfB β₀) T) ∧
    ((controllabilityMatrix (Matrix.companion α) (ccfB β₀)).submatrix id (fun k : Fin n => (k, (0 :
        Fin 1)))).det =
      (-1) ^ (n * (n - 1) / 2) * β₀ ^ n :=
  -- assembled from the public chapter 13 parts (the bundle is private there)
  ⟨controllableOn_companion α β₀ hβ, det_controllabilityMatrix_companion α β₀ hβ⟩

/-- Helper (no book label, l14:ex:duality (b)): `A_o = PA_cᵀP`. -/
lemma ocfA_eq_rev (α : Fin n → ℝ) :
    ocfA α = (Matrix.of fun i j : Fin n => if j = Fin.rev i then (1 : ℝ) else 0) *
        (Matrix.companion α)ᵀ *
      (Matrix.of fun i j : Fin n => if j = Fin.rev i then (1 : ℝ) else 0) := by
  ext i j
  rw [mul_revMat_apply, revMat_mul_apply]
  simp only [ocfA, Matrix.companion, of_apply, transpose_apply, Fin.val_rev]
  split_ifs <;> first | rfl | omega

/-- Helper (no book label, l14:ex:duality (b)): `C_o = (PB_c)ᵀ` with `β₀ = 1`. -/
lemma ocfC_eq_rev :
    (ocfC : Matrix (Fin 1) (Fin n) ℝ) =
      ((Matrix.of fun i j : Fin n => if j = Fin.rev i then (1 : ℝ) else 0) *
        (ccfB 1 : Matrix (Fin n) (Fin 1) ℝ))ᵀ := by
  ext i j
  rw [transpose_apply, revMat_mul_apply]
  simp only [ocfC, ccfB, of_apply, Fin.val_rev]
  split_ifs <;> first | rfl | omega

/-- `l14:pro:companion` The observable canonical form `(A_o, C_o)` (`ocfA`, `ocfC`) is
observable for every choice of `α₀, …, α_{n-1}`, and `det 𝒪(A_o, C_o) = 1`.
DECISION: `𝒪` (single output) is made square by reindexing rows `(k, 0) ↦ k`. -/
private theorem companion_observable (α : Fin n → ℝ) :
    (∀ T : ℝ, 0 < T → ObservableOn (ocfA α) ocfC T) ∧
    ((observabilityMatrix (ocfA α) ocfC).submatrix (fun k : Fin n => (k, (0 : Fin 1))) id).det = 1
        := by
  set P : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => if j = Fin.rev i then 1 else 0
    with hPdef
  have hPP : P * P = 1 := revMat_mul_self
  have hPt : Pᵀ = P := revMat_transpose
  have hPinv : P⁻¹ = P := inv_eq_left_inv hPP
  have hPdet : IsUnit P.det := by
    have := congrArg det hPP
    rw [det_mul, det_one] at this
    exact isUnit_iff_ne_zero.mpr fun h0 => by simp [h0] at this
  have hA : ocfA α = P * (Matrix.companion α)ᵀ * P := ocfA_eq_rev α
  have hC : (ocfC : Matrix (Fin 1) (Fin n) ℝ) = (P * (ccfB 1 : Matrix (Fin n) (Fin 1) ℝ))ᵀ :=
    ocfC_eq_rev
  have hAt : (ocfA α)ᵀ = P⁻¹ * Matrix.companion α * P := by
    rw [hA, hPinv]
    simp only [transpose_mul, transpose_transpose, hPt, Matrix.mul_assoc]
  have hCt : (ocfC : Matrix (Fin 1) (Fin n) ℝ)ᵀ = P⁻¹ * (ccfB 1 : Matrix (Fin n) (Fin 1) ℝ) := by
    rw [hC, hPinv, transpose_transpose]
  refine ⟨fun T hT => ?_, ?_⟩
  · rw [observableOn_iff_controllableOn _ _ hT, hAt, hCt]
    exact (controllable_similarity_iff _ _ _ hPdet T).2
      ((companion_controllable α 1 one_ne_zero).1 T hT)
  · have hO : ((observabilityMatrix (ocfA α) ocfC).submatrix (fun k : Fin n => (k, (0 : Fin 1)))
      id)ᵀ =
        ((controllabilityMatrix (Matrix.companion α) (ccfB 1)).submatrix id
          (fun k : Fin n => (k, (0 : Fin 1)))).submatrix Fin.revPerm id := by
      rw [transpose_submatrix, obsMatrix_transpose, hAt, hCt, ctrbMatrix_similarity _ _ _ hPdet,
        hPinv]
      ext i k
      simp only [submatrix_apply, id, Fin.revPerm_apply]
      exact revMat_mul_apply _ i (k, 0)
    rw [← det_transpose, hO, det_permute, (companion_controllable α 1 one_ne_zero).2,
      sign_revPerm]
    push_cast
    rw [one_pow, mul_one, ← mul_pow]
    norm_num

end S12

section PartsA

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix

variable {n m p : ℕ}
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

section PartsA

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix

variable {n m p : ℕ}
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-! ## The chapter 14 results, one theorem per part (observability on an interval, the Gramian)

Each theorem below is one part of one of George's results above (observability on an interval and
the observability operator, Definitions 14.1, 14.2, Proposition 14.1 and Theorem 14.1; its adjoint
and null space, Propositions 14.2 and 14.3; the observability Gramian, Theorem 14.2 and
Proposition 14.4; least-squares reconstruction, Theorem 14.3; the single-output Kalman test,
Theorem 14.6), stated as he states it and proved from it. Parts that are the unfolding of a
definition, and parts that one of George's helpers above already states (tagged there), get no
theorem here. -/

-- Single-output Kalman test
/-- With one output (`C` a row), for `T > 0`, `ẋ = Ax`, `y = Cx` is observable on `[0, T]` iff
the square observability matrix `[C; CA; …; CA^{n-1}]` is nonsingular. The controllability
counterpart is `controllableOn_iff_det_ctrb`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 14.6. -/
@[blueprint "thm:observableOn-iff-det-single"
  (title := "Kalman test with one output")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{1\times n}$ and
    $T > 0$. The system $\dot x = Ax$, $y = Cx$ is observable on $[0, T]$
    (\cref{def:observableOn}) if and only if the square observability matrix
    (\cref{def:observabilityMatrix}) is nonsingular:
    \[
    \det \begin{bmatrix} C \\ CA \\ \vdots \\ CA^{n-1} \end{bmatrix} \ne 0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~14.6.
  -/)
  (proof := /-- By the Kalman rank condition (Theorem~14.6) the system is observable on
    $[0, T]$ if and only if $\operatorname{rank}\mathcal O(A, C) = n$, that is, if and only if
    $\mathcal O(A, C)x = 0$ only for $x = 0$. With one output the rows of $\mathcal O(A, C)$ are
    exactly the rows $C, CA, \dots, CA^{n-1}$ of the square matrix, and a square matrix has
    trivial null space if and only if its determinant is nonzero. -/)]
theorem observableOn_iff_det_single (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin 1) (Fin n) ℝ) {T : ℝ} (hT : 0 < T) :
    ObservableOn A C T ↔
      ((observabilityMatrix A C).submatrix (fun k : Fin n => (k, (0 : Fin 1))) id).det ≠ 0 := by
  rw [observableOn_iff_rank A C hT, rank_eq_iff_mulVec, Ne,
    ← Matrix.exists_mulVec_eq_zero_iff]
  have h : ∀ x : Fin n → ℝ, observabilityMatrix A C *ᵥ x = 0 ↔
      (observabilityMatrix A C).submatrix (fun k : Fin n => (k, (0 : Fin 1))) id *ᵥ x = 0 := by
    intro x
    constructor
    · intro hx
      ext k
      exact congrFun hx (k, 0)
    · intro hx
      ext ⟨k, i⟩
      rw [Subsingleton.elim i 0]
      exact congrFun hx k
  simp only [h]
  constructor
  · rintro hx ⟨v, hv0, hv⟩
    exact hv0 (hx v hv)
  · intro hx v hv
    by_contra hv0
    exact hx ⟨v, hv0, hv⟩

-- Removing the effect of a known input
/-- With a recorded admissible input `u` on `[0, T]`, `T > 0`, the output `y(t)` of
`ẋ = Ax + Bu`, `y = Cx + Du` from `x(0) = x₀` (`forcedOutput`) satisfies
`y(t) - ∫₀ᵗ Ce^{A(t-τ)}Bu(τ) dτ - Du(t) = Ce^{At}x₀` for every `t ∈ [0, T]`: subtracting the
known response to `u` leaves the zero-input response. The closest ControlLib statement is
`output_eq_of_isCTSolutionOn`, for classical solutions with piecewise-continuous inputs.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 14.1. -/
@[blueprint "thm:forcedOutput-sub-integral-sub-mulVec-eq"
  (title := "Removing the effect of a known input")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $D \in \mathbb{R}^{p\times m}$ and $T > 0$, and let $u$ be an
    admissible input on $[0, T]$ (\cref{def:admissible}). For every $x_0 \in \mathbb{R}^n$ let
    $y(t)$ be the output of $\dot x = Ax + Bu$, $y = Cx + Du$ from $x(0) = x_0$
    (\cref{def:forcedOutput}). Then for every $t \in [0, T]$
    \[
    y(t) - \int_0^t Ce^{A(t-\tau)}Bu(\tau)\,d\tau - Du(t) = Ce^{At}x_0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~14.1.
  -/)
  (proof := /-- By definition $y(t) = Ce^{At}x_0 + C\int_0^t e^{A(t-\tau)}Bu(\tau)\,d\tau +
    Du(t)$ (\cref{def:finalState}). The input is square integrable on $(0, t] \subseteq (0, T]$
    and $\tau \mapsto e^{A(t-\tau)}B$ is bounded on $[0, t]$, so the integrand is integrable and
    the constant matrix $C$ moves inside the integral. -/)]
theorem forcedOutput_sub_integral_sub_mulVec_eq (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    (T : ℝ) (hT : 0 < T) (u : ℝ → Fin m → ℝ) (hu : Admissible T u) :
    ∀ x₀ : Fin n → ℝ, ∀ t ∈ Set.Icc 0 T,
      forcedOutput A B C D x₀ u t - (∫ τ in (0)..t, C *ᵥ (NormedSpace.exp ((t - τ) • A) *ᵥ
        (B *ᵥ u τ))) - D *ᵥ u t = C *ᵥ (NormedSpace.exp (t • A) *ᵥ x₀) :=
  (knownInput A B C D T hT u hu).1

-- The input does not matter
/-- With a recorded admissible input `u` on `[0, T]`, `T > 0`, the initial state of
`ẋ = Ax + Bu`, `y = Cx + Du` is determined by the output on `[0, T]` (two initial states with the
same `forcedOutput` on `[0, T]` are equal) iff `ẋ = Ax`, `y = Cx` is observable on `[0, T]`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 14.1. -/
@[blueprint "thm:forcedOutput-determines-iff-observableOn"
  (title := "The input does not matter")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $D \in \mathbb{R}^{p\times m}$ and $T > 0$, and let $u$ be an
    admissible input on $[0, T]$ (\cref{def:admissible}). Write $y_{x_0}$ for the output of
    $\dot x = Ax + Bu$, $y = Cx + Du$ from $x(0) = x_0$ under $u$ (\cref{def:forcedOutput}).
    Then the following are equivalent: whenever $y_{x_0}(t) = y_{\hat x_0}(t)$ for every
    $t \in [0, T]$, $x_0 = \hat x_0$; and $\dot x = Ax$, $y = Cx$ is observable on $[0, T]$
    (\cref{def:observableOn}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~14.1.
  -/)
  (proof := /-- By \cref{thm:forcedOutput-sub-integral-sub-mulVec-eq}, for $t \in [0, T]$,
    $y_{x_0}(t) = Ce^{At}x_0 + r(t)$ with $r(t) = \int_0^t Ce^{A(t-\tau)}Bu(\tau)\,d\tau + Du(t)$
    independent of the initial state. So $y_{x_0}(t) = y_{\hat x_0}(t)$ if and only if
    $Ce^{At}x_0 = Ce^{At}\hat x_0$, and the two determination conditions coincide. -/)]
theorem forcedOutput_determines_iff_observableOn (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    (T : ℝ) (hT : 0 < T) (u : ℝ → Fin m → ℝ) (hu : Admissible T u) :
    (∀ x₀ x₀' : Fin n → ℝ,
        (∀ t ∈ Set.Icc 0 T, forcedOutput A B C D x₀ u t = forcedOutput A B C D x₀' u t) →
          x₀ = x₀') ↔ ObservableOn A C T :=
  (knownInput A B C D T hT u hu).2

-- The inner product of continuous signals is defined
/-- For signals `y`, `w` continuous on `[0, T]`, `T > 0`, the function `t ↦ y(t)ᵀw(t)` is
integrable on `[0, T]`, so the inner product `⟨y, w⟩ = ∫₀ᵀ y(t)ᵀw(t) dt` of the signal space
`𝒴_T` is defined.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 14.2. -/
@[blueprint "thm:intervalIntegrable-dotProduct-of-continuousOn"
  (title := "The inner product of continuous signals is defined")
  (latexEnv := "lemma")
  (statement := /-- Let $T > 0$ and let $y, w : \mathbb{R} \to \mathbb{R}^p$ be continuous on
    $[0, T]$. Then $t \mapsto y(t)^{\mathsf{T}} w(t)$ is integrable on $[0, T]$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~14.2.
  -/)
  (proof := /-- The function $t \mapsto y(t)^{\mathsf{T}} w(t)$ is continuous on the compact
    interval $[0, T]$, hence integrable there. -/)]
theorem intervalIntegrable_dotProduct_of_continuousOn (T : ℝ) (hT : 0 < T)
    {y w : ℝ → Fin p → ℝ} (hy : ContinuousOn y (Set.Icc 0 T))
    (hw : ContinuousOn w (Set.Icc 0 T)) :
    IntervalIntegrable (fun t => y t ⬝ᵥ w t) volume 0 T :=
  (obsOp_spec (0 : Matrix (Fin 0) (Fin 0) ℝ) (0 : Matrix (Fin p) (Fin 0) ℝ) T hT).2.2.2.1
    y w hy hw

-- The inner product of continuous signals is symmetric
/-- For signals `y`, `w` continuous on `[0, T]`, `T > 0`,
`∫₀ᵀ y(t)ᵀw(t) dt = ∫₀ᵀ w(t)ᵀy(t) dt`: the inner product of `𝒴_T` is symmetric.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 14.2. -/
@[blueprint "thm:intervalIntegral-dotProduct-comm-of-continuousOn"
  (title := "The inner product of continuous signals is symmetric")
  (latexEnv := "lemma")
  (statement := /-- Let $T > 0$ and let $y, w : \mathbb{R} \to \mathbb{R}^p$ be continuous on
    $[0, T]$. Then
    \[
    \int_0^T y(t)^{\mathsf{T}} w(t)\,dt = \int_0^T w(t)^{\mathsf{T}} y(t)\,dt .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~14.2.
  -/)
  (proof := /-- The integrands agree at every $t$, since
    $y(t)^{\mathsf{T}} w(t) = w(t)^{\mathsf{T}} y(t)$. -/)]
theorem intervalIntegral_dotProduct_comm_of_continuousOn (T : ℝ) (hT : 0 < T)
    {y w : ℝ → Fin p → ℝ} (hy : ContinuousOn y (Set.Icc 0 T))
    (hw : ContinuousOn w (Set.Icc 0 T)) :
    ∫ t in (0)..T, y t ⬝ᵥ w t = ∫ t in (0)..T, w t ⬝ᵥ y t :=
  (obsOp_spec (0 : Matrix (Fin 0) (Fin 0) ℝ) (0 : Matrix (Fin p) (Fin 0) ℝ) T hT).2.2.2.2.1
    y w hy hw

-- The inner product of continuous signals is linear in its first argument
/-- For signals `y`, `w`, `v` continuous on `[0, T]`, `T > 0`, and real `a`, `b`,
`∫₀ᵀ (ay(t) + bw(t))ᵀv(t) dt = a∫₀ᵀ y(t)ᵀv(t) dt + b∫₀ᵀ w(t)ᵀv(t) dt`: the inner product of
`𝒴_T` is linear in its first argument.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 14.2. -/
@[blueprint "thm:intervalIntegral-smul-add-smul-dotProduct-of-continuousOn"
  (title := "The inner product of continuous signals is linear")
  (latexEnv := "lemma")
  (statement := /-- Let $T > 0$, let $y, w, v : \mathbb{R} \to \mathbb{R}^p$ be continuous on
    $[0, T]$ and let $a, b \in \mathbb{R}$. Then
    \[
    \int_0^T \bigl(a y(t) + b w(t)\bigr)^{\mathsf{T}} v(t)\,dt
    = a\int_0^T y(t)^{\mathsf{T}} v(t)\,dt + b\int_0^T w(t)^{\mathsf{T}} v(t)\,dt .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~14.2.
  -/)
  (proof := /-- Expand $\bigl(a y(t) + b w(t)\bigr)^{\mathsf{T}} v(t) = a\,y(t)^{\mathsf{T}} v(t)
    + b\,w(t)^{\mathsf{T}} v(t)$. Both terms are integrable on $[0, T]$
    (\cref{thm:intervalIntegrable-dotProduct-of-continuousOn}), so the integral splits and the
    constants come out. -/)]
theorem intervalIntegral_smul_add_smul_dotProduct_of_continuousOn (T : ℝ) (hT : 0 < T)
    {y w v : ℝ → Fin p → ℝ} (a b : ℝ) (hy : ContinuousOn y (Set.Icc 0 T))
    (hw : ContinuousOn w (Set.Icc 0 T)) (hv : ContinuousOn v (Set.Icc 0 T)) :
    ∫ t in (0)..T, (a • y t + b • w t) ⬝ᵥ v t =
      a * (∫ t in (0)..T, y t ⬝ᵥ v t) + b * ∫ t in (0)..T, w t ⬝ᵥ v t :=
  (obsOp_spec (0 : Matrix (Fin 0) (Fin 0) ℝ) (0 : Matrix (Fin p) (Fin 0) ℝ) T hT).2.2.2.2.2.1
    y w v a b hy hw hv

-- The inner product of continuous signals is nonnegative
/-- For a signal `y` continuous on `[0, T]`, `T > 0`, `∫₀ᵀ y(t)ᵀy(t) dt ≥ 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 14.2. -/
@[blueprint "thm:intervalIntegral-dotProduct-self-nonneg-of-continuousOn"
  (title := "The inner product of continuous signals is nonnegative")
  (latexEnv := "lemma")
  (statement := /-- Let $T > 0$ and let $y : \mathbb{R} \to \mathbb{R}^p$ be continuous on
    $[0, T]$. Then
    \[
    \int_0^T y(t)^{\mathsf{T}} y(t)\,dt \ge 0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~14.2.
  -/)
  (proof := /-- The integrand $y(t)^{\mathsf{T}} y(t) = \sum_j y_j(t)^2$ is nonnegative and
    $0 \le T$. -/)]
theorem intervalIntegral_dotProduct_self_nonneg_of_continuousOn (T : ℝ) (hT : 0 < T)
    {y : ℝ → Fin p → ℝ} (hy : ContinuousOn y (Set.Icc 0 T)) :
    0 ≤ ∫ t in (0)..T, y t ⬝ᵥ y t :=
  ((obsOp_spec (0 : Matrix (Fin 0) (Fin 0) ℝ) (0 : Matrix (Fin p) (Fin 0) ℝ) T hT).2.2.2.2.2.2.1
    y hy).1

-- The inner product of continuous signals is definite
/-- For a signal `y` continuous on `[0, T]`, `T > 0`, `∫₀ᵀ y(t)ᵀy(t) dt = 0` iff `y(t) = 0` for
every `t ∈ [0, T]`: the inner product of `𝒴_T` is definite (signals compared on `[0, T]`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 14.2. -/
@[blueprint "thm:intervalIntegral-dotProduct-self-eq-zero-iff-of-continuousOn"
  (title := "The inner product of continuous signals is definite")
  (latexEnv := "lemma")
  (statement := /-- Let $T > 0$ and let $y : \mathbb{R} \to \mathbb{R}^p$ be continuous on
    $[0, T]$. Then
    \[
    \int_0^T y(t)^{\mathsf{T}} y(t)\,dt = 0
    \iff y(t) = 0 \text{ for every } t \in [0, T] .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~14.2.
  -/)
  (proof := /-- The integrand $y(t)^{\mathsf{T}} y(t)$ is nonnegative and integrable on
    $[0, T]$ (\cref{thm:intervalIntegrable-dotProduct-of-continuousOn}), so its integral vanishes
    if and only if it vanishes for almost every $t \in [0, T]$. Being continuous on $[0, T]$, it
    then vanishes at every $t \in [0, T]$, and $y(t)^{\mathsf{T}} y(t) = 0$ if and only if
    $y(t) = 0$. The converse is immediate. -/)]
theorem intervalIntegral_dotProduct_self_eq_zero_iff_of_continuousOn (T : ℝ) (hT : 0 < T)
    {y : ℝ → Fin p → ℝ} (hy : ContinuousOn y (Set.Icc 0 T)) :
    ∫ t in (0)..T, y t ⬝ᵥ y t = 0 ↔ ∀ t ∈ Set.Icc 0 T, y t = 0 :=
  ((obsOp_spec (0 : Matrix (Fin 0) (Fin 0) ℝ) (0 : Matrix (Fin p) (Fin 0) ℝ) T hT).2.2.2.2.2.2.1
    y hy).2

-- The observability operator is linear
/-- The observability operator `𝓛_o x = (t ↦ Ce^{At}x)` (`obsOp`) is linear:
`𝓛_o(ax + bx') = a𝓛_o x + b𝓛_o x'` for all `x`, `x'` and real `a`, `b`. George states it under
`T > 0`, which plays no role; it is stated here without `T`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 14.2. -/
@[blueprint "thm:obsOp-smul-add-smul"
  (title := "The observability operator is linear")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $C \in \mathbb{R}^{p\times n}$, and let
    $\mathcal L_o$ be the observability operator of $(A, C)$ (\cref{def:obsOp}). For all
    $x, x' \in \mathbb{R}^n$ and $a, b \in \mathbb{R}$,
    \[
    \mathcal L_o(ax + bx') = a\,\mathcal L_o x + b\,\mathcal L_o x' ,
    \]
    as signals $\mathbb{R} \to \mathbb{R}^p$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~14.2.
  -/)
  (proof := /-- At every $t$, $Ce^{At}(ax + bx') = a\,Ce^{At}x + b\,Ce^{At}x'$. -/)]
theorem obsOp_smul_add_smul (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (x x' : Fin n → ℝ) (a b : ℝ) :
    obsOp A C (a • x + b • x') = a • obsOp A C x + b • obsOp A C x' :=
  (obsOp_spec A C 1 one_pos).2.2.2.2.2.2.2.2 x x' a b

-- Observability as a trivial null space
/-- For `T > 0`, `ẋ = Ax`, `y = Cx` is observable on `[0, T]` iff the null space
`𝓝(𝓛_o) = {x : Ce^{At}x = 0 for all t ∈ [0, T]}` of the observability operator is `{0}`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 14.1. -/
@[blueprint "thm:observableOn-iff-nullspace-obsOp-eq-zero"
  (title := "Observability as injectivity")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$ and
    $T > 0$, and let $\mathcal L_o$ be the observability operator of $(A, C)$
    (\cref{def:obsOp}). Then $\dot x = Ax$, $y = Cx$ is observable on $[0, T]$
    (\cref{def:observableOn}) if and only if
    \[
    \mathcal N(\mathcal L_o) = \{\, x \in \mathbb{R}^n : (\mathcal L_o x)(t) = 0
    \text{ for every } t \in [0, T] \,\} = \{0\} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~14.1.
  -/)
  (proof := /-- Observability says exactly that $\mathcal L_o$ is injective on $[0, T]$. If it
    is and $\mathcal L_o x = 0$ on $[0, T]$, then $x$ and $0$ produce the same output, so
    $x = 0$; and $0 \in \mathcal N(\mathcal L_o)$. Conversely, if
    $\mathcal N(\mathcal L_o) = \{0\}$ and $\mathcal L_o x = \mathcal L_o \hat x$ on $[0, T]$,
    then $\mathcal L_o(x - \hat x) = \mathcal L_o x - \mathcal L_o \hat x = 0$ there
    (\cref{thm:obsOp-smul-add-smul}), so $x - \hat x = 0$. -/)]
theorem observableOn_iff_nullspace_obsOp_eq_zero (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (T : ℝ) (hT : 0 < T) :
    ObservableOn A C T ↔ {x : Fin n → ℝ | ∀ t ∈ Set.Icc 0 T, obsOp A C x t = 0} = {0} :=
  (observableOn_iff_injective A C T hT).2.2.1

-- Initial states with the same output
/-- For `T > 0`, two initial states `x`, `x'` produce the same output `𝓛_o x = 𝓛_o x'` on
`[0, T]` iff `x - x'` lies in the null space `𝓝(𝓛_o)` of the observability operator.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 14.1. -/
@[blueprint "thm:obsOp-eqOn-iff-sub-mem-nullspace"
  (title := "Initial states with the same output")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$ and
    $T > 0$, and let $\mathcal L_o$ be the observability operator of $(A, C)$
    (\cref{def:obsOp}). For all $x, \hat x \in \mathbb{R}^n$,
    $(\mathcal L_o x)(t) = (\mathcal L_o \hat x)(t)$ for every $t \in [0, T]$ if and only if
    \[
    x - \hat x \in \mathcal N(\mathcal L_o) = \{\, z \in \mathbb{R}^n : (\mathcal L_o z)(t) = 0
    \text{ for every } t \in [0, T] \,\} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~14.1.
  -/)
  (proof := /-- At every $t$, $(\mathcal L_o(x - \hat x))(t) = Ce^{At}x - Ce^{At}\hat x$. -/)]
theorem obsOp_eqOn_iff_sub_mem_nullspace (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (T : ℝ) (hT : 0 < T) (x x' : Fin n → ℝ) :
    (∀ t ∈ Set.Icc 0 T, obsOp A C x t = obsOp A C x' t) ↔
      x - x' ∈ {z : Fin n → ℝ | ∀ t ∈ Set.Icc 0 T, obsOp A C z t = 0} :=
  (observableOn_iff_injective A C T hT).2.2.2 x x'

-- The null spaces of 𝓛_o and 𝓛_o*𝓛_o
/-- For `T > 0`, the null space `𝓝(𝓛_o)` of the observability operator (initial states with zero
output on `[0, T]`) equals the null space of `𝓛_o^*𝓛_o`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 14.3. -/
@[blueprint "thm:nullspace-obsOp-eq-nullspace-obsAdj-obsOp"
  (title := "Null space of the observability operator")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$ and
    $T > 0$, let $\mathcal L_o$ be the observability operator of $(A, C)$ (\cref{def:obsOp})
    and $\mathcal L_o^*$ its adjoint on $[0, T]$ (\cref{def:obsAdj}). Then
    \[
    \{\, x : (\mathcal L_o x)(t) = 0 \text{ for every } t \in [0, T] \,\}
    = \{\, x : \mathcal L_o^*(\mathcal L_o x) = 0 \,\} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~14.3.
  -/)
  (proof := /-- $\mathcal L_o^*(\mathcal L_o x) = W_o(0, T)x$ (\cref{thm:obsAdj-obsOp}), and
    $W_o(0, T)x = 0$ if and only if $Ce^{At}x = 0$ for every $t \in [0, T]$
    (\cref{thm:obsGramian-mulVec-eq-zero-iff}): if $W_o(0, T)x = 0$ then
    $0 = x^{\mathsf{T}} W_o(0, T)x = \int_0^T \lVert Ce^{At}x\rVert_2^2\,dt$, and the continuous
    nonnegative integrand vanishes on $[0, T]$. -/)]
theorem nullspace_obsOp_eq_nullspace_obsAdj_obsOp (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (T : ℝ) (hT : 0 < T) :
    {x : Fin n → ℝ | ∀ t ∈ Set.Icc 0 T, obsOp A C x t = 0} =
      {x | obsAdj A C T (obsOp A C x) = 0} :=
  (obs_nullspace A C T hT).1

-- The range of the adjoint is the orthogonal complement of the null space
/-- For `T > 0`, the range `𝓡(𝓛_o^*)` of the adjoint of the observability operator on the signals
continuous on `[0, T]` is the orthogonal complement `𝓝(𝓛_o)^⊥` (for the dot product) of the
null space of `𝓛_o`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 14.3. -/
@[blueprint "thm:range-obsAdj-eq-orthogonal-nullspace-obsOp"
  (title := "Range of the adjoint of the observability operator")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$ and
    $T > 0$, let $\mathcal L_o$ be the observability operator of $(A, C)$ (\cref{def:obsOp})
    and $\mathcal L_o^*$ its adjoint on $[0, T]$ (\cref{def:obsAdj}). Then
    \[
    \{\, \mathcal L_o^* y : y \text{ continuous on } [0, T] \,\}
    = \{\, v : x^{\mathsf{T}} v = 0 \text{ for every } x \in \mathcal N(\mathcal L_o) \,\} ,
    \]
    where $\mathcal N(\mathcal L_o) = \{x : (\mathcal L_o x)(t) = 0 \text{ for every }
    t \in [0, T]\}$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~14.3.
  -/)
  (proof := /-- The left side is $\mathcal R(W_o(0, T))$ (\cref{thm:obsAdj-image-eq}), which is
    $\mathcal N(W_o(0, T))^\perp$ (\cref{thm:obsGramian-range-eq-orth}), and
    $\mathcal N(W_o(0, T)) = \mathcal N(\mathcal L_o)$ (\cref{thm:obsNull-eq-ker}). -/)]
theorem range_obsAdj_eq_orthogonal_nullspace_obsOp (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (T : ℝ) (hT : 0 < T) :
    {v : Fin n → ℝ | ∃ y : ℝ → Fin p → ℝ, ContinuousOn y (Set.Icc 0 T) ∧ obsAdj A C T y = v} =
      {v | ∀ x ∈ {x : Fin n → ℝ | ∀ t ∈ Set.Icc 0 T, obsOp A C x t = 0}, x ⬝ᵥ v = 0} :=
  (obs_nullspace A C T hT).2.1

-- Injectivity of 𝓛_o through 𝓛_o*𝓛_o
/-- For `T > 0`, the observability operator is injective on `[0, T]` iff the map
`x ↦ 𝓛_o^*(𝓛_o x)` of `ℝⁿ` is bijective, that is, the `n × n` matrix `𝓛_o^*𝓛_o` is invertible.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 14.3. -/
@[blueprint "thm:obsOp-injective-iff-bijective-obsAdj-obsOp"
  (title := "Injectivity of the observability operator")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$ and
    $T > 0$, let $\mathcal L_o$ be the observability operator of $(A, C)$ (\cref{def:obsOp})
    and $\mathcal L_o^*$ its adjoint on $[0, T]$ (\cref{def:obsAdj}). Then the following are
    equivalent: whenever $(\mathcal L_o x)(t) = (\mathcal L_o \hat x)(t)$ for every
    $t \in [0, T]$, $x = \hat x$; and the map $\mathbb{R}^n \to \mathbb{R}^n$,
    $x \mapsto \mathcal L_o^*(\mathcal L_o x)$, is bijective.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~14.3.
  -/)
  (proof := /-- The first condition is observability on $[0, T]$ (\cref{def:observableOn}),
    which holds if and only if $W_o(0, T)$ is invertible
    (\cref{thm:observableOn-iff-isUnit-obsGramian}). Since
    $\mathcal L_o^*(\mathcal L_o x) = W_o(0, T)x$ (\cref{thm:obsAdj-obsOp}), and a square matrix
    is invertible if and only if multiplication by it is bijective, the two conditions
    agree. -/)]
theorem obsOp_injective_iff_bijective_obsAdj_obsOp (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (T : ℝ) (hT : 0 < T) :
    (∀ x x' : Fin n → ℝ, (∀ t ∈ Set.Icc 0 T, obsOp A C x t = obsOp A C x' t) → x = x') ↔
      Function.Bijective (fun x => obsAdj A C T (obsOp A C x)) :=
  (obs_nullspace A C T hT).2.2

-- Gramian test: positive definiteness
/-- For `T > 0`, `ẋ = Ax`, `y = Cx` is observable on `[0, T]` iff the observability Gramian
`W_o(0, T)` is positive definite.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 14.2. -/
@[blueprint "thm:observableOn-iff-obsGramian-posDef"
  (title := "Gramian test for observability")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$ and
    $T > 0$. The system $\dot x = Ax$, $y = Cx$ is observable on $[0, T]$
    (\cref{def:observableOn}) if and only if $W_o(0, T)$ (\cref{def:obsGramian}) is positive
    definite, $W_o(0, T) > 0$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~14.2.
  -/)
  (proof := /-- Since $(e^{At})^{\mathsf{T}} = e^{A^{\mathsf{T}} t}$, $W_o(0, T)$ is the
    controllability Gramian of $(A^{\mathsf{T}}, C^{\mathsf{T}})$ (\cref{def:gramian}), and
    $(A, C)$ is observable on $[0, T]$ if and only if $(A^{\mathsf{T}}, C^{\mathsf{T}})$ is
    controllable on $[0, T]$: both say that $Ce^{At}x = 0$ on $[0, T]$ only for $x = 0$
    (\cref{thm:observableOn-iff-isUnit-obsGramian}, \cref{thm:controllableOn-iff-isUnit-det}).
    Conclude with \cref{thm:controllableOn-iff-gramian-posDef}. -/)]
theorem observableOn_iff_obsGramian_posDef (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (T : ℝ) (hT : 0 < T) :
    ObservableOn A C T ↔ (obsGramian A C T).PosDef :=
  (observableOn_iff_obsGramian A C T hT).2.1

-- Differential equation for the observability Gramian
/-- As a function of the length `T` of the interval, the observability Gramian satisfies
`d/dT W_o(0, T) = AᵀW_o(0, T) + W_o(0, T)A + CᵀC` at every real `T`, entry by entry.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 14.4. -/
@[blueprint "thm:hasDerivAt-obsGramian"
  (title := "Differential equation for the observability Gramian")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $C \in \mathbb{R}^{p\times n}$. For
    every $T \in \mathbb{R}$ and all $i, j$, the entry $S \mapsto W_o(0, S)_{ij}$
    (\cref{def:obsGramian}) is differentiable at $T$ with
    \[
    \frac{d}{dT}W_o(0, T)_{ij} = \bigl(A^{\mathsf{T}} W_o(0, T) + W_o(0, T)A +
    C^{\mathsf{T}} C\bigr)_{ij} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~14.4.
  -/)
  (proof := /-- Since $(e^{At})^{\mathsf{T}} = e^{A^{\mathsf{T}} t}$, $W_o(0, T)$ is the
    controllability Gramian of $(A^{\mathsf{T}}, C^{\mathsf{T}})$ (\cref{def:gramian}). Apply
    \cref{thm:hasDerivAt-gramian} to $(A^{\mathsf{T}}, C^{\mathsf{T}})$ and use
    $(A^{\mathsf{T}})^{\mathsf{T}} = A$, $(C^{\mathsf{T}})^{\mathsf{T}} = C$. -/)]
theorem hasDerivAt_obsGramian (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (T : ℝ) (i j : Fin n) :
    HasDerivAt (fun S => obsGramian A C S i j)
      ((Aᵀ * obsGramian A C T + obsGramian A C T * A + Cᵀ * C) i j) T :=
  (obsGramian_hasDerivAt A C).1 T i j

-- The observability Gramian vanishes at T = 0
/-- The observability Gramian on the degenerate interval `[0, 0]` is zero: `W_o(0, 0) = 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 14.4. -/
@[blueprint "thm:obsGramian-zero"
  (title := "The observability Gramian at T = 0")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $C \in \mathbb{R}^{p\times n}$. Then
    $W_o(0, 0) = 0$ (\cref{def:obsGramian}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~14.4.
  -/)
  (proof := /-- Every entry is an integral over the interval from $0$ to $0$. -/)]
theorem obsGramian_zero (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    obsGramian A C 0 = 0 :=
  (obsGramian_hasDerivAt A C).2

-- Least-squares reconstruction: the estimate minimizes the residual
/-- If `ẋ = Ax`, `y = Cx` is observable on `[0, T]`, `T > 0`, and `y` is a signal continuous on
`[0, T]`, the estimate `x̂ = W_o(0, T)⁻¹𝓛_o^*y` minimizes the residual energy
`J(x) = ∫₀ᵀ ‖y(t) - Ce^{At}x‖₂² dt` over all initial states `x`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 14.3. -/
@[blueprint "thm:residual-obsGramian-inv-mulVec-obsAdj-le"
  (title := "Least-squares reconstruction")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$ and
    $T > 0$, let $\dot x = Ax$, $y = Cx$ be observable on $[0, T]$ (\cref{def:observableOn}), and
    let $y : \mathbb{R} \to \mathbb{R}^p$ be continuous on $[0, T]$. Let
    \[
    J(x) = \int_0^T \bigl(y(t) - Ce^{At}x\bigr)^{\mathsf{T}}\bigl(y(t) - Ce^{At}x\bigr)\,dt ,
    \qquad \hat x = W_o(0, T)^{-1}\mathcal L_o^* y ,
    \]
    with $W_o(0, T)$ the observability Gramian (\cref{def:obsGramian}) and $\mathcal L_o^*$ the
    adjoint of the observability operator (\cref{def:obsAdj}). Then $J(\hat x) \le J(x)$ for
    every $x \in \mathbb{R}^n$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~14.3.
  -/)
  (proof := /-- $W_o(0, T)$ is positive definite (\cref{thm:observableOn-iff-obsGramian-posDef})
    and $W_o(0, T)\hat x = \mathcal L_o^* y$, so
    $\mathcal L_o^*(y - \mathcal L_o \hat x) = \mathcal L_o^* y - W_o(0, T)\hat x = 0$
    (\cref{thm:obsAdj-obsOp}). With $d = x - \hat x$, expand
    $y - \mathcal L_o x = (y - \mathcal L_o\hat x) - \mathcal L_o d$:
    \[
    J(x) = J(\hat x) - 2\,d^{\mathsf{T}}\mathcal L_o^*(y - \mathcal L_o\hat x)
    + d^{\mathsf{T}} W_o(0, T)\,d = J(\hat x) + d^{\mathsf{T}} W_o(0, T)\,d ,
    \]
    using the adjoint identity (\cref{thm:obsOp-dot}) for the cross term and for
    $\int_0^T \lVert \mathcal L_o d\rVert_2^2 = d^{\mathsf{T}}\mathcal L_o^*\mathcal L_o d$. The
    last term is nonnegative. -/)]
theorem residual_obsGramian_inv_mulVec_obsAdj_le (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (T : ℝ) (hT : 0 < T) (ho : ObservableOn A C T)
    (y : ℝ → Fin p → ℝ) (hy : ContinuousOn y (Set.Icc 0 T)) :
    let J : (Fin n → ℝ) → ℝ := fun x =>
      ∫ t in (0)..T, (y t - C *ᵥ (NormedSpace.exp (t • A) *ᵥ x)) ⬝ᵥ
        (y t - C *ᵥ (NormedSpace.exp (t • A) *ᵥ x))
    let xh := (obsGramian A C T)⁻¹ *ᵥ obsAdj A C T y
    ∀ x : Fin n → ℝ, J xh ≤ J x :=
  (lsq_reconstruct A C T hT ho y hy).2.2.1

-- Least-squares reconstruction: the minimizer is unique
/-- If `ẋ = Ax`, `y = Cx` is observable on `[0, T]`, `T > 0`, and `y` is a signal continuous on
`[0, T]`, the estimate `x̂ = W_o(0, T)⁻¹𝓛_o^*y` is the only initial state with the minimal residual
energy `J(x̂) = ∫₀ᵀ ‖y(t) - Ce^{At}x̂‖₂² dt`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 14.3. -/
@[blueprint "thm:eq-obsGramian-inv-mulVec-obsAdj-of-residual-eq"
  (title := "The least-squares estimate is unique")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$ and
    $T > 0$, let $\dot x = Ax$, $y = Cx$ be observable on $[0, T]$ (\cref{def:observableOn}), and
    let $y : \mathbb{R} \to \mathbb{R}^p$ be continuous on $[0, T]$. With $J$ and
    $\hat x = W_o(0, T)^{-1}\mathcal L_o^* y$ as in
    \cref{thm:residual-obsGramian-inv-mulVec-obsAdj-le}, every $x \in \mathbb{R}^n$ with
    $J(x) = J(\hat x)$ equals $\hat x$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~14.3.
  -/)
  (proof := /-- As in the proof of \cref{thm:residual-obsGramian-inv-mulVec-obsAdj-le},
    $J(x) = J(\hat x) + d^{\mathsf{T}} W_o(0, T)\,d$ with $d = x - \hat x$. If $J(x) = J(\hat x)$
    then $d^{\mathsf{T}} W_o(0, T)\,d = 0$, and $W_o(0, T)$ is positive definite
    (\cref{thm:observableOn-iff-obsGramian-posDef}), so $d = 0$. -/)]
theorem eq_obsGramian_inv_mulVec_obsAdj_of_residual_eq (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (T : ℝ) (hT : 0 < T) (ho : ObservableOn A C T)
    (y : ℝ → Fin p → ℝ) (hy : ContinuousOn y (Set.Icc 0 T)) :
    let J : (Fin n → ℝ) → ℝ := fun x =>
      ∫ t in (0)..T, (y t - C *ᵥ (NormedSpace.exp (t • A) *ᵥ x)) ⬝ᵥ
        (y t - C *ᵥ (NormedSpace.exp (t • A) *ᵥ x))
    let xh := (obsGramian A C T)⁻¹ *ᵥ obsAdj A C T y
    ∀ x : Fin n → ℝ, J x = J xh → x = xh :=
  (lsq_reconstruct A C T hT ho y hy).2.2.2.1

-- Least-squares reconstruction recovers the true initial state
/-- If `ẋ = Ax`, `y = Cx` is observable on `[0, T]`, `T > 0`, and the signal `y` is the output
`y(t) = Ce^{At}x₀` on `[0, T]` of an initial state `x₀`, the estimate `W_o(0, T)⁻¹𝓛_o^*y` is
exactly `x₀`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 14.3. -/
@[blueprint "thm:obsGramian-inv-mulVec-obsAdj-eq-of-output-eq"
  (title := "Least squares recovers the initial state")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$ and
    $T > 0$, let $\dot x = Ax$, $y = Cx$ be observable on $[0, T]$ (\cref{def:observableOn}), and
    let $y : \mathbb{R} \to \mathbb{R}^p$ be continuous on $[0, T]$. If $x_0 \in \mathbb{R}^n$ and
    $y(t) = Ce^{At}x_0$ for every $t \in [0, T]$, then
    \[
    W_o(0, T)^{-1}\mathcal L_o^* y = x_0 ,
    \]
    with $W_o(0, T)$ the observability Gramian (\cref{def:obsGramian}) and $\mathcal L_o^*$ the
    adjoint of the observability operator (\cref{def:obsAdj}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~14.3.
  -/)
  (proof := /-- The integrands of $\mathcal L_o^* y$ and $\mathcal L_o^*(\mathcal L_o x_0)$ agree
    on $[0, T]$, so $\mathcal L_o^* y = \mathcal L_o^*\mathcal L_o x_0 = W_o(0, T)x_0$
    (\cref{thm:obsAdj-obsOp}). $W_o(0, T)$ is invertible
    (\cref{thm:observableOn-iff-isUnit-obsGramian}), hence
    $W_o(0, T)^{-1}\mathcal L_o^* y = x_0$. -/)]
theorem obsGramian_inv_mulVec_obsAdj_eq_of_output_eq (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (T : ℝ) (hT : 0 < T) (ho : ObservableOn A C T)
    (y : ℝ → Fin p → ℝ) (hy : ContinuousOn y (Set.Icc 0 T)) (x₀ : Fin n → ℝ)
    (hx₀ : ∀ t ∈ Set.Icc 0 T, y t = C *ᵥ (NormedSpace.exp (t • A) *ᵥ x₀)) :
    (obsGramian A C T)⁻¹ *ᵥ obsAdj A C T y = x₀ :=
  (lsq_reconstruct A C T hT ho y hy).2.2.2.2 x₀ hx₀

end PartsA

end PartsA

section PartsB

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix

variable {n m p : ℕ}
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

section PartsB

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix

variable {n m p : ℕ}
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-! ## The chapter 14 results, one theorem per part

Each theorem below is one part of one of George's results above (the quiet ellipsoid,
Proposition 14.7; the infinite-horizon Gramian, Theorem 14.4; the Kalman rank test, Theorem 14.6,
and Corollary 14.1; coordinate changes, Proposition 14.8; observable canonical forms,
Proposition 14.9; the PBH and modal tests, Theorems 14.7–14.9; and the main observability
theorem, Theorem 14.10), stated as he states it and proved from it. -/

-- The quiet set is an ellipsoid
/-- If `ẋ = Ax`, `y = Cx` is observable on `[0, T]`, `T > 0`, the set `𝒬_T` of initial states
whose zero-input output `y(t) = Ce^{At}x` has energy `∫₀ᵀ ‖y(t)‖₂² dt` at most one is the
ellipsoid `{x : xᵀW_o(0, T)x ≤ 1}`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 14.7. -/
@[blueprint "thm:output-energy-le-one-eq-ellipsoid"
  (title := "The quiet ellipsoid")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$ and
    $T > 0$, and let $\dot x = Ax$, $y = Cx$ be observable on $[0, T]$
    (\cref{def:observableOn}). Then the set of initial states whose output on $[0, T]$ has
    energy at most one is
    \[
    \mathcal{Q}_T = \Bigl\{\, x \in \mathbb{R}^n :
    \int_0^T (Ce^{At}x)^{\mathsf{T}}(Ce^{At}x)\,dt \le 1 \,\Bigr\}
    = \{\, x \in \mathbb{R}^n : x^{\mathsf{T}} W_o(0, T)\,x \le 1 \,\} ,
    \]
    where $W_o(0, T)$ is the observability Gramian (\cref{def:obsGramian}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~14.7.
  -/)
  (proof := /-- For every $x \in \mathbb{R}^n$ the output energy is
    $\int_0^T (Ce^{At}x)^{\mathsf{T}}(Ce^{At}x)\,dt = x^{\mathsf{T}} W_o(0, T)x$
    (\cref{thm:outputEnergy}), so the two conditions on $x$ agree. -/)]
theorem output_energy_le_one_eq_ellipsoid {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (T : ℝ) (hT : 0 < T) (ho : ObservableOn A C T) :
    {x : Fin n → ℝ | ∫ t in (0)..T, (C *ᵥ (NormedSpace.exp ((t : ℝ) • A) *ᵥ x)) ⬝ᵥ
        (C *ᵥ (NormedSpace.exp ((t : ℝ) • A) *ᵥ x)) ≤ 1} =
      {x | x ⬝ᵥ (obsGramian A C T *ᵥ x) ≤ 1} :=
  (quiet_ellipsoid A C T hT ho).1

-- The quiet ellipsoid is the image of the unit ball under the square root of the inverse Gramian
/-- If `ẋ = Ax`, `y = Cx` is observable on `[0, T]`, `T > 0`, and `S` is a positive semidefinite
square root of the inverse Gramian (`S * S = W_o(0, T)⁻¹`, the book's `W_o(0, T)^{-1/2}`), the
ellipsoid `{x : xᵀW_o(0, T)x ≤ 1}` is `{Sv : vᵀv ≤ 1}`. Such an `S` exists: `exists_psd_sqrt`
applied to `W_o(0, T)⁻¹`, which is positive definite because `W_o(0, T)` is (the Gramian test,
Theorem 14.2, with Mathlib's `Matrix.PosDef.inv`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 14.7. -/
@[blueprint "thm:ellipsoid-obsGramian-eq-image-sqrt-inv"
  (title := "The quiet ellipsoid as an image of the unit ball")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$ and
    $T > 0$, and let $\dot x = Ax$, $y = Cx$ be observable on $[0, T]$
    (\cref{def:observableOn}). If $S \in \mathbb{R}^{n\times n}$ is positive semidefinite with
    $S^2 = W_o(0, T)^{-1}$ (\cref{def:obsGramian}), then
    \[
    \{\, x \in \mathbb{R}^n : x^{\mathsf{T}} W_o(0, T)\,x \le 1 \,\}
    = \{\, Sv : v \in \mathbb{R}^n,\ v^{\mathsf{T}} v \le 1 \,\} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~14.7.
  -/)
  (proof := /-- $W_o(0, T)$ is positive definite (Theorem~14.2), so $W_o(0, T)^{-1} = S^2$ is
    invertible and $S$ is symmetric and invertible, with $W_o(0, T) = (SS)^{-1}$. For $x = Sv$,
    $x^{\mathsf{T}} W_o(0, T)x = v^{\mathsf{T}} S(SS)^{-1}Sv = v^{\mathsf{T}} v$, and every $x$ is
    $Sv$ for $v = S^{-1}x$. -/)]
theorem ellipsoid_obsGramian_eq_image_sqrt_inv {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (T : ℝ) (hT : 0 < T) (ho : ObservableOn A C T)
    (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosSemidef) (hSS : S * S = (obsGramian A C T)⁻¹) :
    {x : Fin n → ℝ | x ⬝ᵥ (obsGramian A C T *ᵥ x) ≤ 1} =
      {x | ∃ v : Fin n → ℝ, v ⬝ᵥ v ≤ 1 ∧ x = S *ᵥ v} :=
  (quiet_ellipsoid A C T hT ho).2.2.1 S hS hSS

-- The eigenvalues of the observability Gramian are positive
/-- If `ẋ = Ax`, `y = Cx` is observable on `[0, T]`, `T > 0`, every eigenvalue `λ` of the
Gramian `W_o(0, T)` with a unit eigenvector is positive: the semi-axes `1/√λ` of the quiet
ellipsoid are defined.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 14.7. -/
@[blueprint "thm:pos-of-obsGramian-mulVec-eq-smul"
  (title := "The eigenvalues of the observability Gramian are positive")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$ and
    $T > 0$, and let $\dot x = Ax$, $y = Cx$ be observable on $[0, T]$
    (\cref{def:observableOn}). If $\lambda \in \mathbb{R}$ and $v \in \mathbb{R}^n$ satisfy
    $v^{\mathsf{T}} v = 1$ and $W_o(0, T)v = \lambda v$ (\cref{def:obsGramian}), then
    $\lambda > 0$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~14.7.
  -/)
  (proof := /-- $\lambda = \lambda v^{\mathsf{T}} v = v^{\mathsf{T}} W_o(0, T)v > 0$, since
    $W_o(0, T)$ is positive definite (Theorem~14.2) and $v \ne 0$. -/)]
theorem pos_of_obsGramian_mulVec_eq_smul {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (T : ℝ) (hT : 0 < T) (ho : ObservableOn A C T)
    (lam : ℝ) (v : Fin n → ℝ) (hv : v ⬝ᵥ v = 1) (hW : obsGramian A C T *ᵥ v = lam • v) :
    0 < lam :=
  ((quiet_ellipsoid A C T hT ho).2.2.2.2 lam v hv hW).1

-- The semi-axes of the quiet ellipsoid
/-- If `ẋ = Ax`, `y = Cx` is observable on `[0, T]`, `T > 0`, and `v` is a unit eigenvector of
the Gramian `W_o(0, T)` for the eigenvalue `λ`, the multiple `sv` lies in the ellipsoid
`{x : xᵀW_o(0, T)x ≤ 1}` iff `|s| ≤ 1/√λ`: the ellipsoid has a principal semi-axis of length
`1/√λ` along `v`. An orthonormal eigenbasis of the symmetric `W_o(0, T)` is Mathlib's
`Matrix.IsHermitian.eigenvectorBasis`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 14.7. -/
@[blueprint "thm:smul-mem-ellipsoid-obsGramian-iff"
  (title := "The semi-axes of the quiet ellipsoid")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$ and
    $T > 0$, and let $\dot x = Ax$, $y = Cx$ be observable on $[0, T]$
    (\cref{def:observableOn}). If $\lambda \in \mathbb{R}$ and $v \in \mathbb{R}^n$ satisfy
    $v^{\mathsf{T}} v = 1$ and $W_o(0, T)v = \lambda v$ (\cref{def:obsGramian}), then for every
    $s \in \mathbb{R}$
    \[
    sv \in \{\, x \in \mathbb{R}^n : x^{\mathsf{T}} W_o(0, T)\,x \le 1 \,\}
    \iff \lvert s\rvert \le \frac{1}{\sqrt{\lambda}} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~14.7.
  -/)
  (proof := /-- $\lambda > 0$ (\cref{thm:pos-of-obsGramian-mulVec-eq-smul}) and
    $(sv)^{\mathsf{T}} W_o(0, T)(sv) = s^2\lambda\, v^{\mathsf{T}} v
    = (\lvert s\rvert\sqrt{\lambda})^2$. This is at most one if and only if
    $\lvert s\rvert\sqrt{\lambda} \le 1$, that is, $\lvert s\rvert \le 1/\sqrt{\lambda}$. -/)]
theorem smul_mem_ellipsoid_obsGramian_iff {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (T : ℝ) (hT : 0 < T) (ho : ObservableOn A C T)
    (lam : ℝ) (v : Fin n → ℝ) (hv : v ⬝ᵥ v = 1) (hW : obsGramian A C T *ᵥ v = lam • v)
    (s : ℝ) :
    s • v ∈ {x : Fin n → ℝ | x ⬝ᵥ (obsGramian A C T *ᵥ x) ≤ 1} ↔ |s| ≤ 1 / Real.sqrt lam :=
  ((quiet_ellipsoid A C T hT ho).2.2.2.2 lam v hv hW).2 s

-- The infinite-horizon observability Gramian is the limit of the Gramians
/-- If `A` is Hurwitz, `W_o(0, T) → W_{o,∞}` as `T → ∞`, entrywise (the topology of matrices).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 14.4. -/
@[blueprint "thm:obsGramian-tendsto-obsGramianInf"
  (title := "The infinite-horizon observability Gramian is the limit of the Gramians")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ be Hurwitz
    (\cref{def:stability-isHurwitz}) and $C \in \mathbb{R}^{p\times n}$. Then
    \[
    \lim_{T\to\infty} W_o(0, T) = W_{o,\infty},
    \]
    entry by entry, where $W_o(0, T)$ is the observability Gramian (\cref{def:obsGramian}) and
    $W_{o,\infty}$ the infinite-horizon observability Gramian (\cref{def:obsGramianInf}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~14.4.
  -/)
  (proof := /-- By duality (Theorem~14.12), $W_o(0, T)$ and $W_{o,\infty}$ are the
    controllability Gramians $W_c(0, T)$ and $W_{c,\infty}$ of $(A^{\mathsf{T}}, C^{\mathsf{T}})$,
    since $(e^{At})^{\mathsf{T}} = e^{A^{\mathsf{T}} t}$. $A^{\mathsf{T}}$ has the spectrum of $A$,
    so it is Hurwitz, and \cref{thm:gramian-tendsto-gramianInf} applies. -/)]
theorem obsGramian_tendsto_obsGramianInf {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (hA : IsHurwitz A) :
    Tendsto (fun T => obsGramian A C T) atTop (𝓝 (obsGramianInf A C)) :=
  (obsGramianInf_spec A C hA).2.1

-- The infinite-horizon observability Gramian is positive semidefinite
/-- If `A` is Hurwitz, the infinite-horizon observability Gramian `W_{o,∞}` is symmetric
positive semidefinite. The chapter 10 port has the ingredients for `Q = CᵀC`: symmetry
(`transpose_integral_exp_transpose_mul_mul_exp`) and the quadratic form
(`integral_quadForm_exp_smul_mulVec_eq`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 14.4. -/
@[blueprint "thm:obsGramianInf-posSemidef"
  (title := "The infinite-horizon observability Gramian is positive semidefinite")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ be Hurwitz
    (\cref{def:stability-isHurwitz}) and $C \in \mathbb{R}^{p\times n}$. Then the
    infinite-horizon observability Gramian $W_{o,\infty}$ (\cref{def:obsGramianInf}) is
    symmetric positive semidefinite.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~14.4.
  -/)
  (proof := /-- The integrand $e^{A^{\mathsf{T}} t}C^{\mathsf{T}} Ce^{At}$ is symmetric, so
    $W_{o,\infty}$ is. Its entries are integrable because $A$ is Hurwitz, so for
    $x \in \mathbb{R}^n$,
    $x^{\mathsf{T}} W_{o,\infty}x = \int_0^\infty \lVert Ce^{At}x\rVert_2^2\,dt \ge 0$. (By
    duality, Theorem~14.12, this is \cref{thm:gramianInf-posSemidef} for
    $(A^{\mathsf{T}}, C^{\mathsf{T}})$.) -/)]
theorem obsGramianInf_posSemidef {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (hA : IsHurwitz A) :
    (obsGramianInf A C).PosSemidef :=
  (obsGramianInf_spec A C hA).2.2.1

-- The Lyapunov equation determines the infinite-horizon observability Gramian
/-- If `A` is Hurwitz, every solution `W` of the Lyapunov equation `AᵀW + WA = −CᵀC` equals the
infinite-horizon observability Gramian `W_{o,∞}`: the solution is unique among all matrices,
symmetric or not. The chapter 10 port has the uniqueness only among symmetric solutions
(`eq_integral_exp_transpose_mul_mul_exp_of_lyapunov_eq`, with `Q = CᵀC`), and the fact that
`W_{o,∞}` solves the equation (`integral_exp_transpose_mul_mul_exp_solves_lyapunov`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 14.4. -/
@[blueprint "thm:eq-obsGramianInf-of-lyapunov"
  (title := "The Lyapunov equation determines the infinite-horizon observability Gramian")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ be Hurwitz
    (\cref{def:stability-isHurwitz}), let $C \in \mathbb{R}^{p\times n}$, and let
    $W_{o,\infty}$ be the infinite-horizon observability Gramian of $(A, C)$
    (\cref{def:obsGramianInf}). If $W \in \mathbb{R}^{n\times n}$ satisfies
    \[
    A^{\mathsf{T}} W + WA = -C^{\mathsf{T}} C,
    \]
    then $W = W_{o,\infty}$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~14.4.
  -/)
  (proof := /-- The equation reads $A_cW + WA_c^{\mathsf{T}} = -B_cB_c^{\mathsf{T}}$ with
    $A_c = A^{\mathsf{T}}$, Hurwitz since it has the spectrum of $A$, and $B_c = C^{\mathsf{T}}$.
    By \cref{thm:eq-gramianInf-of-lyapunov}, $W$ is the infinite-horizon controllability
    Gramian of $(A^{\mathsf{T}}, C^{\mathsf{T}})$, which is $W_{o,\infty}$ because
    $(e^{At})^{\mathsf{T}} = e^{A^{\mathsf{T}} t}$. -/)]
theorem eq_obsGramianInf_of_lyapunov {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (hA : IsHurwitz A) (W : Matrix (Fin n) (Fin n) ℝ)
    (hW : Aᵀ * W + W * A = -(Cᵀ * C)) :
    W = obsGramianInf A C :=
  (obsGramianInf_spec A C hA).2.2.2.2.1 W hW

-- The finite-horizon observability Gramian is bounded by the infinite-horizon one
/-- If `A` is Hurwitz, `W_o(0, T) ⪯ W_{o,∞}` in the Loewner order for every real `T`:
`W_{o,∞} − W_o(0, T)` is positive semidefinite. For `T < 0` the oriented integral `W_o(0, T)`
is negative semidefinite, so the bound holds there too.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 14.4. -/
@[blueprint "thm:obsGramian-le-obsGramianInf"
  (title := "The finite-horizon observability Gramian is bounded by the infinite-horizon one")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ be Hurwitz
    (\cref{def:stability-isHurwitz}) and $C \in \mathbb{R}^{p\times n}$. Then for every
    $T \in \mathbb{R}$ the matrix
    \[
    W_{o,\infty} - W_o(0, T)
    \]
    is symmetric positive semidefinite, that is $W_o(0, T) \le W_{o,\infty}$, where $W_o(0, T)$
    is the observability Gramian (\cref{def:obsGramian}, an oriented integral when $T < 0$) and
    $W_{o,\infty}$ the infinite-horizon observability Gramian (\cref{def:obsGramianInf}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~14.4.
  -/)
  (proof := /-- By duality (Theorem~14.12), $W_o(0, T)$ and $W_{o,\infty}$ are the
    controllability Gramians $W_c(0, T)$ and $W_{c,\infty}$ of $(A^{\mathsf{T}}, C^{\mathsf{T}})$,
    and $A^{\mathsf{T}}$ is Hurwitz; apply \cref{thm:gramian-le-gramianInf}. Directly: with
    $g(t) = \lVert Ce^{At}x\rVert_2^2 \ge 0$, $x^{\mathsf{T}} W_o(0, T)x = \int_0^T g \le
    \int_0^\infty g = x^{\mathsf{T}} W_{o,\infty}x$ for $T \ge 0$, and
    $\int_0^T g \le 0$ for $T < 0$. -/)]
theorem obsGramian_le_obsGramianInf {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (hA : IsHurwitz A) (T : ℝ) :
    (obsGramianInf A C - obsGramian A C T).PosSemidef :=
  (obsGramianInf_spec A C hA).2.2.2.2.2.1 T

-- The infinite-horizon observability Gramian is positive definite iff some Gramian is
/-- If `A` is Hurwitz, the infinite-horizon observability Gramian `W_{o,∞}` is positive definite
if and only if the Gramian `W_o(0, T)` is positive definite for some `T > 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 14.4. -/
@[blueprint "thm:obsGramianInf-posDef-iff-exists-obsGramian-posDef"
  (title := "Positive definite iff some finite-horizon observability Gramian is")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ be Hurwitz
    (\cref{def:stability-isHurwitz}), let $C \in \mathbb{R}^{p\times n}$, and let
    $W_{o,\infty}$ be the infinite-horizon observability Gramian of $(A, C)$
    (\cref{def:obsGramianInf}). Then $W_{o,\infty}$ is positive definite if and only if the
    Gramian $W_o(0, T)$ (\cref{def:obsGramian}) is positive definite for some $T > 0$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~14.4.
  -/)
  (proof := /-- By duality (Theorem~14.12) the two Gramians are those of
    $(A^{\mathsf{T}}, C^{\mathsf{T}})$, and $A^{\mathsf{T}}$ is Hurwitz; apply
    \cref{thm:gramianInf-posDef-iff-exists-gramian-posDef}. In the book's terms: if
    $W_o(0, T) > 0$ then $W_{o,\infty} \ge W_o(0, T) > 0$
    (\cref{thm:obsGramian-le-obsGramianInf}); conversely, if $W_{o,\infty} > 0$ but $W_o(0, T)x = 0$
    for some $x \ne 0$, then $Ce^{At}x = 0$ on $[0, T]$, hence for all $t \ge 0$ by analyticity,
    and $x^{\mathsf{T}} W_{o,\infty}x = 0$. -/)]
theorem obsGramianInf_posDef_iff_exists_obsGramian_posDef {p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (hA : IsHurwitz A) :
    (obsGramianInf A C).PosDef ↔ ∃ T, 0 < T ∧ (obsGramian A C T).PosDef :=
  (obsGramianInf_spec A C hA).2.2.2.2.2.2.2.1

-- The infinite-horizon observability Gramian is positive definite iff every Gramian is
/-- If `A` is Hurwitz, the infinite-horizon observability Gramian `W_{o,∞}` is positive definite
if and only if the Gramian `W_o(0, T)` is positive definite for every `T > 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 14.4. -/
@[blueprint "thm:obsGramianInf-posDef-iff-forall-obsGramian-posDef"
  (title := "Positive definite iff every finite-horizon observability Gramian is")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ be Hurwitz
    (\cref{def:stability-isHurwitz}), let $C \in \mathbb{R}^{p\times n}$, and let
    $W_{o,\infty}$ be the infinite-horizon observability Gramian of $(A, C)$
    (\cref{def:obsGramianInf}). Then $W_{o,\infty}$ is positive definite if and only if the
    Gramian $W_o(0, T)$ (\cref{def:obsGramian}) is positive definite for every $T > 0$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~14.4.
  -/)
  (proof := /-- By duality (Theorem~14.12) the two Gramians are those of
    $(A^{\mathsf{T}}, C^{\mathsf{T}})$, and $A^{\mathsf{T}}$ is Hurwitz; apply
    \cref{thm:gramianInf-posDef-iff-forall-gramian-posDef}. Equivalently: $W_o(0, T) > 0$ is
    observability on $[0, T]$ (Theorem~14.2), which does not depend on $T > 0$
    (\cref{thm:forall-observableOn-iff-rank-observabilityMatrix}), so ``for every $T > 0$'' and
    ``for some $T > 0$'' agree, and
    \cref{thm:obsGramianInf-posDef-iff-exists-obsGramian-posDef} applies. -/)]
theorem obsGramianInf_posDef_iff_forall_obsGramian_posDef {p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (hA : IsHurwitz A) :
    (obsGramianInf A C).PosDef ↔ ∀ T, 0 < T → (obsGramian A C T).PosDef :=
  (obsGramianInf_spec A C hA).2.2.2.2.2.2.2.2

-- Observable on some interval iff the Kalman rank condition holds
/-- `ẋ = Ax`, `y = Cx` is observable on `[0, T]` (`ObservableOn`) for some `T > 0` iff the
observability matrix `𝒪(A, C)` has rank `n`. ControlLib's algebraic counterpart is
`isObservable_iff_observabilityMatrix_rank_eq`, about `IsObservable`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 14.6. -/
@[blueprint "thm:exists-observableOn-iff-rank-observabilityMatrix"
  (title := "Observable on some interval iff the Kalman rank condition holds")
  (latexEnv := "corollary")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $C \in \mathbb{R}^{p\times n}$. The
    system $\dot x = Ax$, $y = Cx$ is observable on $[0, T]$ (\cref{def:observableOn}) for some
    $T > 0$ if and only if
    \[
    \operatorname{rank}\,\mathcal{O}(A, C) = n
    \]
    (\cref{def:observabilityMatrix}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~14.6.
  -/)
  (proof := /-- For each $T > 0$, observability on $[0, T]$ is equivalent to
    $\operatorname{rank}\,\mathcal{O}(A, C) = n$ (\cref{thm:observableOn-iff-rank}). So
    observability on some $[0, T]$ gives the rank condition, and the rank condition gives
    observability on $[0, 1]$. -/)]
theorem exists_observableOn_iff_rank_observabilityMatrix {p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    (∃ T : ℝ, 0 < T ∧ ObservableOn A C T) ↔ (observabilityMatrix A C).rank = n :=
  (kalman_rank_obs A C).2.1

-- Observable on every interval iff the Kalman rank condition holds
/-- `ẋ = Ax`, `y = Cx` is observable on `[0, T]` (`ObservableOn`) for every `T > 0` iff the
observability matrix `𝒪(A, C)` has rank `n`. ControlLib's algebraic counterpart is
`isObservable_iff_observabilityMatrix_rank_eq`, about `IsObservable`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 14.6. -/
@[blueprint "thm:forall-observableOn-iff-rank-observabilityMatrix"
  (title := "Observable on every interval iff the Kalman rank condition holds")
  (latexEnv := "corollary")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $C \in \mathbb{R}^{p\times n}$. The
    system $\dot x = Ax$, $y = Cx$ is observable on $[0, T]$ (\cref{def:observableOn}) for every
    $T > 0$ if and only if
    \[
    \operatorname{rank}\,\mathcal{O}(A, C) = n
    \]
    (\cref{def:observabilityMatrix}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~14.6.
  -/)
  (proof := /-- For each $T > 0$, observability on $[0, T]$ is equivalent to
    $\operatorname{rank}\,\mathcal{O}(A, C) = n$ (\cref{thm:observableOn-iff-rank}). So
    observability on every $[0, T]$ gives the rank condition (take $T = 1$), and the rank
    condition gives observability on each $[0, T]$. -/)]
theorem forall_observableOn_iff_rank_observabilityMatrix {p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    (∀ T : ℝ, 0 < T → ObservableOn A C T) ↔ (observabilityMatrix A C).rank = n :=
  (kalman_rank_obs A C).2.2

-- The null space of the observability Gramian is that of 𝒪
/-- For `T > 0`, the null space of the observability Gramian `W_o(0, T)` is the null space of
the observability matrix `𝒪(A, C)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 14.1. -/
@[blueprint "thm:ker-obsGramian-eq-ker-observabilityMatrix"
  (title := "The null space of the observability Gramian")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$ and
    $T > 0$. Then
    \[
    \mathcal{N}\bigl(W_o(0, T)\bigr) = \mathcal{N}\bigl(\mathcal{O}(A, C)\bigr)
    \]
    (\cref{def:obsGramian}, \cref{def:observabilityMatrix}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~14.1.
  -/)
  (proof := /-- By Theorem~14.2, $W_o(0, T)x = 0$ if and only if $Ce^{At}x = 0$ for
    $t \in [0, T]$. This holds if and only if $CA^kx = 0$ for every $k$: in one direction
    differentiate $k$ times at $t = 0$; in the other expand $e^{At} = \sum_k (t^k/k!)A^k$. By
    Cayley--Hamilton the condition for all $k$ is the condition for $k < n$, that is,
    $\mathcal{O}(A, C)x = 0$. -/)]
theorem ker_obsGramian_eq_ker_observabilityMatrix {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) {T : ℝ} (hT : 0 < T) :
    LinearMap.ker (obsGramian A C T).mulVecLin =
      LinearMap.ker (observabilityMatrix A C).mulVecLin :=
  ((unobservable_subspace A C).1 T hT).1

-- The range of the observability Gramian is that of 𝒪ᵀ
/-- For `T > 0`, the column space of the observability Gramian `W_o(0, T)` is the column space
of `𝒪(A, C)ᵀ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 14.1. -/
@[blueprint "thm:range-obsGramian-eq-range-transpose-observabilityMatrix"
  (title := "The range of the observability Gramian")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$ and
    $T > 0$. Then
    \[
    \mathcal{R}\bigl(W_o(0, T)\bigr) = \mathcal{R}\bigl(\mathcal{O}(A, C)^{\mathsf{T}}\bigr)
    \]
    (\cref{def:obsGramian}, \cref{def:observabilityMatrix}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~14.1.
  -/)
  (proof := /-- Take orthogonal complements in
    \cref{thm:ker-obsGramian-eq-ker-observabilityMatrix}:
    $\mathcal{N}(W_o)^\perp = \mathcal{R}(W_o)$ for the symmetric $W_o = W_o(0, T)$, and
    $\mathcal{N}(\mathcal{O})^\perp = \mathcal{R}(\mathcal{O}^{\mathsf{T}})$. (By duality,
    Theorem~14.12, this is \cref{thm:range-gramian-eq-range-ctrb} for
    $(A^{\mathsf{T}}, C^{\mathsf{T}})$, as $\mathcal{O}(A, C)^{\mathsf{T}} =
    \mathcal{C}(A^{\mathsf{T}}, C^{\mathsf{T}})$.) -/)]
theorem range_obsGramian_eq_range_transpose_observabilityMatrix {p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) {T : ℝ} (hT : 0 < T) :
    LinearMap.range (obsGramian A C T).mulVecLin =
      LinearMap.range (observabilityMatrix A C)ᵀ.mulVecLin :=
  ((unobservable_subspace A C).1 T hT).2.1

-- The unobservable subspace is the null space of 𝒪
/-- For `T > 0`, the initial states whose zero-input output `Ce^{At}x` vanishes on `[0, T]`
(the unobservable subspace on `[0, T]`) form the null space of the observability matrix
`𝒪(A, C)`. ControlLib's `unobservableSubspace` is the same subspace, defined algebraically over
`ℂ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 14.1. -/
@[blueprint "thm:setOf-output-eq-zero-eq-ker-observabilityMatrix"
  (title := "The unobservable subspace is the null space of the observability matrix")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$ and
    $T > 0$. Then
    \[
    \{\, x \in \mathbb{R}^n : Ce^{At}x = 0 \text{ for all } t \in [0, T] \,\}
    = \mathcal{N}\bigl(\mathcal{O}(A, C)\bigr)
    \]
    (\cref{def:observabilityMatrix}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~14.1.
  -/)
  (proof := /-- $Ce^{At}x = 0$ on $[0, T]$ if and only if $CA^kx = 0$ for every $k$: in one
    direction differentiate $k$ times at $t = 0$; in the other expand
    $e^{At} = \sum_k (t^k/k!)A^k$. By Cayley--Hamilton this is $CA^kx = 0$ for $k < n$, that is,
    $\mathcal{O}(A, C)x = 0$. -/)]
theorem setOf_output_eq_zero_eq_ker_observabilityMatrix {p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) {T : ℝ} (hT : 0 < T) :
    {x : Fin n → ℝ | ∀ t ∈ Set.Icc 0 T, C *ᵥ (NormedSpace.exp ((t : ℝ) • A) *ᵥ x) = 0} =
      (LinearMap.ker (observabilityMatrix A C).mulVecLin : Set (Fin n → ℝ)) :=
  ((unobservable_subspace A C).1 T hT).2.2

-- The null space of 𝒪 is A-invariant
/-- The null space of the observability matrix `𝒪(A, C)` is `A`-invariant. ControlLib's
`A_mulVec_mem_unobservableSubspace_of_mem` is the same fact for complex `A` and `C`, stated for
`unobservableSubspace`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 14.1. -/
@[blueprint "thm:mulVec-mem-ker-observabilityMatrix"
  (title := "The null space of the observability matrix is invariant")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $C \in \mathbb{R}^{p\times n}$. If
    $\mathcal{O}(A, C)x = 0$ (\cref{def:observabilityMatrix}), then
    $\mathcal{O}(A, C)Ax = 0$: the subspace $\mathcal{N}(\mathcal{O}(A, C))$ is invariant
    under $A$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~14.1.
  -/)
  (proof := /-- $\mathcal{O}x = 0$ means $CA^kx = 0$ for $0 \le k \le n - 1$, hence for every
    $k$, since $A^n$ is a combination of $I, A, \dots, A^{n-1}$ (Cayley--Hamilton). Then
    $CA^k(Ax) = CA^{k+1}x = 0$ for every $k$, so $\mathcal{O}(Ax) = 0$. -/)]
theorem mulVec_mem_ker_observabilityMatrix {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    ∀ x ∈ LinearMap.ker (observabilityMatrix A C).mulVecLin,
      A *ᵥ x ∈ LinearMap.ker (observabilityMatrix A C).mulVecLin :=
  (unobservable_subspace A C).2.2

-- The observability matrix under a change of coordinates
/-- A change of coordinates `x = Pz` multiplies the observability matrix by `P` on the right:
`𝒪(P⁻¹AP, CP) = 𝒪(A, C)P`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 14.8. -/
@[blueprint "thm:observabilityMatrix-similarity"
  (title := "The observability matrix under a change of coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$ and let
    $P \in \mathbb{R}^{n\times n}$ be invertible. Then
    \[
    \mathcal{O}(P^{-1}AP, CP) = \mathcal{O}(A, C)\,P
    \]
    (\cref{def:observabilityMatrix}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~14.8.
  -/)
  (proof := /-- $CP(P^{-1}AP)^k = CA^kP$, the inner factors $PP^{-1}$ cancelling; compare the
    blocks. -/)]
theorem observabilityMatrix_similarity {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) :
    observabilityMatrix (P⁻¹ * A * P) (C * P) = observabilityMatrix A C * P :=
  (obs_invariance A C P hP).1

-- The observability Gramian under a change of coordinates
/-- A change of coordinates `x = Pz` transforms the observability Gramian by congruence:
`Ŵ_o(0, T) = PᵀW_o(0, T)P` for `Â = P⁻¹AP`, `Ĉ = CP`, at every real `T`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 14.8. -/
@[blueprint "thm:obsGramian-similarity"
  (title := "The observability Gramian under a change of coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$, let
    $P \in \mathbb{R}^{n\times n}$ be invertible and $T \in \mathbb{R}$. Then the observability
    Gramians (\cref{def:obsGramian}) of $(P^{-1}AP, CP)$ and $(A, C)$ satisfy
    \[
    W_o(0, T)\big|_{(P^{-1}AP,\, CP)} = P^{\mathsf{T}}\, W_o(0, T)\big|_{(A, C)}\, P .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~14.8.
  -/)
  (proof := /-- $e^{P^{-1}APt} = P^{-1}e^{At}P$, so $CPe^{P^{-1}APt} = Ce^{At}P$ and the
    integrand $(CPe^{P^{-1}APt})^{\mathsf{T}}(CPe^{P^{-1}APt})$ is
    $P^{\mathsf{T}} e^{A^{\mathsf{T}} t}C^{\mathsf{T}} Ce^{At}P$. The constant factors
    $P^{\mathsf{T}}$ and $P$ come out of the integral. -/)]
theorem obsGramian_similarity {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) (T : ℝ) :
    obsGramian (P⁻¹ * A * P) (C * P) T = Pᵀ * obsGramian A C T * P :=
  (obs_invariance A C P hP).2.1 T

-- Observability is invariant under a change of coordinates
/-- `ż = P⁻¹APz`, `y = CPz` is observable on `[0, T]` iff `ẋ = Ax`, `y = Cx` is, for every real
`T` (`P` invertible). It implies the book's statement, where "observable" means observable on
`[0, T]` for every `T > 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 14.8. -/
@[blueprint "thm:observableOn-similarity-iff"
  (title := "Observability is invariant under a change of coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$, let
    $P \in \mathbb{R}^{n\times n}$ be invertible and $T \in \mathbb{R}$. Then
    $\dot z = P^{-1}APz$, $y = CPz$ is observable on $[0, T]$ if and only if
    $\dot x = Ax$, $y = Cx$ is (\cref{def:observableOn}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~14.8.
  -/)
  (proof := /-- $e^{P^{-1}APt} = P^{-1}e^{At}P$, so the output of the transformed system from
    $z$ is $CPe^{P^{-1}APt}z = Ce^{At}(Pz)$, the output of the original system from $Pz$. Two
    initial states $z, z'$ give the same output if and only if $Pz, Pz'$ do, and
    $z = z'$ if and only if $Pz = Pz'$. -/)]
theorem observableOn_similarity_iff {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) (T : ℝ) :
    ObservableOn (P⁻¹ * A * P) (C * P) T ↔ ObservableOn A C T :=
  (obs_invariance A C P hP).2.2.1 T

-- The unobservable subspaces correspond under a change of coordinates
/-- A change of coordinates `x = Pz` maps the unobservable subspaces: `𝒩(𝒪(P⁻¹AP, CP))` is the
image of `𝒩(𝒪(A, C))` under `x ↦ P⁻¹x`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 14.8. -/
@[blueprint "thm:ker-observabilityMatrix-similarity"
  (title := "The unobservable subspace under a change of coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$ and let
    $P \in \mathbb{R}^{n\times n}$ be invertible. Then
    \[
    \mathcal{N}\bigl(\mathcal{O}(P^{-1}AP, CP)\bigr)
    = P^{-1}\mathcal{N}\bigl(\mathcal{O}(A, C)\bigr)
    = \{\, P^{-1}x : \mathcal{O}(A, C)x = 0 \,\}
    \]
    (\cref{def:observabilityMatrix}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~14.8.
  -/)
  (proof := /-- By \cref{thm:observabilityMatrix-similarity},
    $\mathcal{O}(P^{-1}AP, CP)z = \mathcal{O}(A, C)Pz$, which vanishes if and only if
    $Pz \in \mathcal{N}(\mathcal{O}(A, C))$, that is, $z = P^{-1}(Pz)$ with
    $Pz \in \mathcal{N}(\mathcal{O}(A, C))$. -/)]
theorem ker_observabilityMatrix_similarity {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) :
    LinearMap.ker (observabilityMatrix (P⁻¹ * A * P) (C * P)).mulVecLin =
      (LinearMap.ker (observabilityMatrix A C).mulVecLin).map P⁻¹.mulVecLin :=
  (obs_invariance A C P hP).2.2.2

-- Observable canonical forms are observable
/-- The observable canonical form `(A_o, C_o)` (`ocfA α`, `ocfC`) is observable on every
`[0, T]`, `T > 0`, for every choice of the coefficients `α₀, …, α_{n-1}`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 14.9. -/
@[blueprint "thm:observableOn-ocfA-ocfC"
  (title := "Observable canonical forms are observable")
  (latexEnv := "lemma")
  (statement := /-- Let $\alpha_0, \dots, \alpha_{n-1} \in \mathbb{R}$ and let $(A_o, C_o)$ be
    the observable canonical form (\cref{def:ocfA}, \cref{def:ocfC}). For every $T > 0$, the
    system $\dot x = A_ox$, $y = C_ox$ is observable on $[0, T]$ (\cref{def:observableOn}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~14.9.
  -/)
  (proof := /-- The square observability matrix $\mathcal{O}(A_o, C_o)$ has determinant $1$
    (\cref{thm:det-observabilityMatrix-ocfA-ocfC}), so it has rank $n$, and the Kalman rank
    condition (\cref{thm:observableOn-iff-rank}) applies. -/)]
theorem observableOn_ocfA_ocfC (α : Fin n → ℝ) :
    ∀ T : ℝ, 0 < T → ObservableOn (ocfA α) ocfC T :=
  (companion_observable α).1

-- The observability matrix of an observable canonical form
/-- For the observable canonical form `(A_o, C_o)` (`ocfA α`, `ocfC`), the observability matrix,
made square by indexing its rows `(k, 0)` by `k`, has determinant `1`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 14.9. -/
@[blueprint "thm:det-observabilityMatrix-ocfA-ocfC"
  (title := "The observability matrix of an observable canonical form")
  (latexEnv := "lemma")
  (statement := /-- Let $\alpha_0, \dots, \alpha_{n-1} \in \mathbb{R}$ and let $(A_o, C_o)$ be
    the observable canonical form (\cref{def:ocfA}, \cref{def:ocfC}). The single-output
    observability matrix
    $\mathcal{O}(A_o, C_o) = [C_o;\ C_oA_o;\ \cdots;\ C_oA_o^{n-1}] \in \mathbb{R}^{n\times n}$
    (\cref{def:observabilityMatrix}) satisfies
    \[
    \det\,\mathcal{O}(A_o, C_o) = 1 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~14.9.
  -/)
  (proof := /-- Multiplication on the right by $A_o$ sends $e_i^{\mathsf{T}}$ to
    $e_{i+1}^{\mathsf{T}} - \alpha_{n-i}e_1^{\mathsf{T}}$ for $i \le n - 1$. By induction on $k$,
    $C_oA_o^k = e_{k+1}^{\mathsf{T}} + (\text{a combination of } e_1^{\mathsf{T}}, \dots,
    e_k^{\mathsf{T}})$ for $0 \le k \le n - 1$. So row $k + 1$ of $\mathcal{O}(A_o, C_o)$ has a
    $1$ in column $k + 1$ and zeros to its right: the matrix is lower triangular with ones on
    the diagonal, and its determinant is $1$. -/)]
theorem det_observabilityMatrix_ocfA_ocfC (α : Fin n → ℝ) :
    ((observabilityMatrix (ocfA α) ocfC).submatrix (fun k : Fin n => (k, (0 : Fin 1))) id).det =
      1 :=
  (companion_observable α).2

-- PBH eigenvector test
/-- For `T > 0`, `ẋ = Ax`, `y = Cx` is not observable on `[0, T]` iff some nonzero complex
eigenvector `η` of `A` (`Aη = μη`) satisfies `Cη = 0`. ControlLib's algebraic version, for
complex `A` and `C` and `IsObservable`, is `not_isObservable_implies_hautus_failure` with
`hautus_failure_implies_not_isObservable`. George writes the condition
`∃ μ η, η ≠ 0 ∧ Aη = μη ∧ Cη = 0`; it is restated here with `η ≠ 0` as a binder.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 14.7. -/
@[blueprint "thm:not-observableOn-iff-exists-eigenvector"
  (title := "PBH eigenvector test")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$ and
    $T > 0$. The system $\dot x = Ax$, $y = Cx$ is \emph{not} observable on $[0, T]$
    (\cref{def:observableOn}) if and only if there are a nonzero $\eta \in \mathbb{C}^n$ and
    $\mu \in \mathbb{C}$ with
    \[
    A\eta = \mu\eta \qquad\text{and}\qquad C\eta = 0 ,
    \]
    $A$ and $C$ read as complex matrices (\cref{def:matrix-complexify}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~14.7.
  -/)
  (proof := /-- ($\Leftarrow$) $CA^k\eta = \mu^kC\eta = 0$ for every $k$, so
    $\mathcal{O}(A, C)\eta = 0$ with $\eta \ne 0$ and $\operatorname{rank}\mathcal{O}(A, C) < n$
    (the rank of a real matrix is the same over $\mathbb{R}$ and over $\mathbb{C}$); the system
    is not observable by the Kalman rank test (\cref{thm:observableOn-iff-rank}).
    ($\Rightarrow$) If the system is not observable, $\mathcal{V} = \{\eta \in \mathbb{C}^n :
    \mathcal{O}(A, C)\eta = 0\}$ is nonzero and invariant under $A$
    (\cref{thm:mulVec-mem-ker-observabilityMatrix}, whose argument is algebraic). The restriction
    of $A$ to $\mathcal{V}$ has an eigenvector $\eta$, and $C\eta = 0$ is the first block of
    $\mathcal{O}(A, C)\eta = 0$. -/)]
theorem not_observableOn_iff_exists_eigenvector {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (T : ℝ) (hT : 0 < T) :
    ¬ ObservableOn A C T ↔
      ∃ η ≠ 0, ∃ μ : ℂ, complexify A *ᵥ η = μ • η ∧ complexify C *ᵥ η = 0 :=
  (pbh_eigenvector_obs A C T hT).trans
    ⟨fun ⟨μ, η, h0, hA, hC⟩ => ⟨η, h0, μ, hA, hC⟩, fun ⟨η, h0, μ, hA, hC⟩ => ⟨μ, η, h0, hA, hC⟩⟩

-- PBH rank test at every s ∈ ℂ
/-- PBH rank test: for `T > 0`, `ẋ = Ax`, `y = Cx` is observable on `[0, T]` iff
`rank [sI - A; C] = n` for every `s ∈ ℂ`. The matrix `[sI - A; C]` is ControlLib's
`hautusObservabilityMatrix`, and ControlLib's algebraic version, for complex `A` and `C` and
`IsObservable`, is `isObservable_iff_hautus`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 14.8. -/
@[blueprint "thm:observableOn-iff-pbh-rank-all"
  (title := "PBH rank test")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$, read as
    complex matrices (\cref{def:matrix-complexify}), and $T > 0$. The system $\dot x = Ax$,
    $y = Cx$ is observable on $[0, T]$ (\cref{def:observableOn}) if and only if
    \[
    \operatorname{rank}\begin{bmatrix}sI - A\\ C\end{bmatrix} = n
    \qquad \text{for every } s \in \mathbb{C}
    \]
    (\cref{def:hautusObservabilityMatrix}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~14.8.
  -/)
  (proof := /-- If $s \notin \sigma(A)$, $sI - A$ is invertible and the rank is already $n$
    from the top block. So the condition for every $s$ is the condition for every
    $s \in \sigma(A)$, which is \cref{thm:observableOn-iff-pbh-rank}. -/)]
theorem observableOn_iff_pbh_rank_all {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (T : ℝ) (hT : 0 < T) :
    ObservableOn A C T ↔
      ∀ s : ℂ, (fromRows (s • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A)
        (complexify C)).rank = n :=
  (pbh_rank_obs A C T hT).1

-- PBH rank test at the eigenvalues
/-- PBH rank test at the eigenvalues: for `T > 0`, `ẋ = Ax`, `y = Cx` is observable on `[0, T]`
iff `rank [λI - A; C] = n` for every eigenvalue `λ ∈ σ(A)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 14.8. -/
@[blueprint "thm:observableOn-iff-pbh-rank"
  (title := "PBH rank test at the eigenvalues")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$, read as
    complex matrices (\cref{def:matrix-complexify}), and $T > 0$. The system $\dot x = Ax$,
    $y = Cx$ is observable on $[0, T]$ (\cref{def:observableOn}) if and only if
    \[
    \operatorname{rank}\begin{bmatrix}\lambda I - A\\ C\end{bmatrix} = n
    \qquad \text{for every } \lambda \in \sigma(A)
    \]
    (\cref{def:hautusObservabilityMatrix}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~14.8.
  -/)
  (proof := /-- For $\lambda \in \sigma(A)$ the rank is less than $n$ if and only if some
    $\eta \ne 0$ in $\mathbb{C}^n$ has $(\lambda I - A)\eta = 0$ and $C\eta = 0$, that is,
    $A\eta = \lambda\eta$ and $C\eta = 0$. So the rank drops at some eigenvalue if and only if
    the condition of the eigenvector test holds
    (\cref{thm:not-observableOn-iff-exists-eigenvector}), every eigenvector's eigenvalue lying
    in $\sigma(A)$. -/)]
theorem observableOn_iff_pbh_rank {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (T : ℝ) (hT : 0 < T) :
    ObservableOn A C T ↔ ∀ μ ∈ spectrum ℂ (complexify A),
      (fromRows (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify C)).rank = n :=
  (pbh_rank_obs A C T hT).2

-- Modal test: the rank of [λI - J; Ĉ]
/-- Let `J = M⁻¹AM` be a Jordan form of `A` (over `ℂ`), `Ĉ = CM`, `λ` an eigenvalue of `A` with
geometric multiplicity `g`, and `Ĉ_λ` the columns of `Ĉ` at the first columns of the Jordan
blocks of `J` for `λ`. Then `rank [λI - J; Ĉ] = (n - g) + rank Ĉ_λ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 14.9. -/
@[blueprint "thm:rank-fromRows-jordanForm"
  (title := "Modal test: the rank of the PBH matrix in Jordan coordinates")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $C \in \mathbb{R}^{p\times n}$, read
    as complex matrices (\cref{def:matrix-complexify}). Let $M \in \mathbb{C}^{n\times n}$ be
    invertible with $J = M^{-1}AM$ in Jordan form (\cref{def:isJordanForm}), let
    $\hat C = CM$, let $\lambda \in \sigma(A)$, and let
    $g = \dim_{\mathbb{C}} \mathcal{N}(\lambda I - A)$. Let $\hat C_\lambda$ be the matrix
    formed by the columns of $\hat C$ at the first columns of the Jordan blocks of $J$ for
    $\lambda$ (\cref{def:jordanFirstCols}). Then
    \[
    \operatorname{rank}\begin{bmatrix}\lambda I - J\\ \hat C\end{bmatrix} = (n - g) +
    \operatorname{rank}\,\hat C_\lambda .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~14.9.
  -/)
  (proof := /-- Order the columns of $\begin{bmatrix}\lambda I - J\\ \hat C\end{bmatrix}$ by
    Jordan block. A column in a block for $\mu \ne \lambda$, or a column of a $\lambda$-block
    other than its first, owns a pivot row of $\lambda I - J$ that no other column uses, so in a
    vanishing combination of the columns its coefficient is zero. The first columns of the
    $\lambda$-blocks vanish in the $\lambda I - J$ part and equal the columns of
    $\hat C_\lambda$ in the $\hat C$ part. So the column space has dimension
    $(n - L) + \operatorname{rank}\,\hat C_\lambda$, with $L$ the number of $\lambda$-blocks,
    and $L = g$ (\cref{thm:card-jordanFirstCols-eq-finrank-ker}). -/)]
theorem rank_fromRows_jordanForm {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (M : Matrix (Fin n) (Fin n) ℂ) (hM : IsUnit M.det)
    (hJ : IsJordanForm (M⁻¹ * complexify A * M)) (μ : ℂ) (hμ : μ ∈ spectrum ℂ (complexify A)) :
    (fromRows (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - M⁻¹ * complexify A * M)
        (complexify C * M)).rank =
      (n - Module.finrank ℂ
        (LinearMap.ker (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A).mulVecLin)) +
      ((complexify C * M).submatrix id
        (fun j : jordanFirstCols (M⁻¹ * complexify A * M) μ => (j : Fin n))).rank :=
  (modal_test_obs A C M hM hJ μ hμ).2.1

-- Observability of LTI systems: the equivalent conditions
/-- For any `T > 0` the following are equivalent: (i) `ẋ = Ax`, `y = Cx` is observable on
`[0, T]` (`ObservableOn`); (ii) the Gramian `W_o(0, T)` (`obsGramian`) is invertible; (iii)
`rank [Cᵀ, AᵀCᵀ, …, (Aᵀ)^{n-1}Cᵀ] = n` (`controllabilityMatrix Aᵀ Cᵀ`), i.e.
`rank 𝒪(A, C) = n` (`observabilityMatrix`); (iv) every eigenvector `η` of `A` (over `ℂ`) has
`Cη ≠ 0`; (v) `rank [λI - A; C] = n` for every `λ ∈ σ(A)`. Condition (vi), on Jordan forms, is
`observability_tfae_jordan`. ControlLib's algebraic counterparts are
`isObservable_iff_observabilityMatrix_rank_eq` and `isObservable_iff_hautus` (for complex `A`,
`C` and every `μ ∈ ℂ`), about `IsObservable`. George's (iv) reads "no `η ≠ 0` has `Aη = μη` and
`Cη = 0`"; it is restated here in the book's positive form.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 14.10. -/
@[blueprint "thm:observableOn-tfae"
  (title := "Observability of LTI systems")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$ and
    $T > 0$, and let $A_{\mathbb C}$, $C_{\mathbb C}$ be their complexifications
    (\cref{def:matrix-complexify}) and $\sigma(A)$ the spectrum of $A_{\mathbb C}$. The following
    are equivalent:
    \begin{enumerate}[label=(\roman*)]
    \item $\dot x = Ax$, $y = Cx$ is observable on $[0, T]$ (\cref{def:observableOn});
    \item the Gramian $W_o(0, T)$ (\cref{def:obsGramian}) is invertible;
    \item[(iii)] $\operatorname{rank}\begin{bmatrix}C^{\mathsf T} & A^{\mathsf T} C^{\mathsf T}
      & \cdots & (A^{\mathsf T})^{n-1}C^{\mathsf T}\end{bmatrix}
      = \operatorname{rank}\,\mathcal{C}(A^{\mathsf T}, C^{\mathsf T}) = n$
      (\cref{def:controllabilityMatrix});
    \item[(iii$'$)] $\operatorname{rank}\,\mathcal{O}(A, C) = n$
      (\cref{def:observabilityMatrix});
    \item[(iv)] for every $\mu \in \mathbb{C}$ and every $\eta \in \mathbb{C}^n$ with
      $\eta \ne 0$ and $A_{\mathbb C}\eta = \mu\eta$, one has $C_{\mathbb C}\eta \ne 0$;
    \item[(v)] $\operatorname{rank}_{\mathbb C}\begin{bmatrix}\mu I - A_{\mathbb C}\\
      C_{\mathbb C}\end{bmatrix} = n$ for every $\mu \in \sigma(A)$.
    \end{enumerate}

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~14.10, conditions (i)--(v).
  -/)
  (proof := /-- Each condition is compared with (i). (i) $\Leftrightarrow$ (ii) is the Gramian
    test, Theorem~14.2. (i) $\Leftrightarrow$ (iii$'$) is the Kalman rank test
    (\cref{thm:observableOn-iff-rank}), and (iii) $\Leftrightarrow$ (iii$'$) because
    $\mathcal{O}(A, C)^{\mathsf T} = \mathcal{C}(A^{\mathsf T}, C^{\mathsf T})$ and transposing
    preserves rank. (i) $\Leftrightarrow$ (iv) is the eigenvector test
    (\cref{thm:not-observableOn-iff-exists-eigenvector}). (i) $\Leftrightarrow$ (v) is the rank
    test at the eigenvalues (\cref{thm:observableOn-iff-pbh-rank}). -/)]
theorem observableOn_tfae {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (T : ℝ) (hT : 0 < T) :
    List.TFAE [ObservableOn A C T,
      IsUnit (obsGramian A C T).det,
      (controllabilityMatrix Aᵀ Cᵀ).rank = n,
      (observabilityMatrix A C).rank = n,
      ∀ (μ : ℂ) (η : Fin n → ℂ), η ≠ 0 → complexify A *ᵥ η = μ • η → complexify C *ᵥ η ≠ 0,
      ∀ μ ∈ spectrum ℂ (complexify A),
        (fromRows (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify C)).rank =
          n] := by
  have e : (¬ ∃ (μ : ℂ) (η : Fin n → ℂ), η ≠ 0 ∧ complexify A *ᵥ η = μ • η ∧
      complexify C *ᵥ η = 0) ↔
      ∀ (μ : ℂ) (η : Fin n → ℂ), η ≠ 0 → complexify A *ᵥ η = μ • η → complexify C *ᵥ η ≠ 0 :=
    ⟨fun h μ η hη hA hC => h ⟨μ, η, hη, hA, hC⟩, fun h ⟨μ, η, hη, hA, hC⟩ => h μ η hη hA hC⟩
  have h := (observability_tfae A C T hT).1
  rw [e] at h
  exact h

-- Observability of LTI systems: the Hurwitz clause
/-- If `A` is Hurwitz and `W` solves the Lyapunov equation `AᵀW + WA = -CᵀC`, then
`ẋ = Ax`, `y = Cx` is observable on `[0, T]`, `T > 0`, if and only if `W` is positive definite.
The chapter 10 port identifies such a `W` (when symmetric) with `∫₀^∞ e^{Aᵀt}CᵀCe^{At} dt`
(`eq_integral_exp_transpose_mul_mul_exp_of_lyapunov_eq`, with `Q = CᵀC`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 14.10. -/
@[blueprint "thm:observableOn-iff-posDef-of-isHurwitz"
  (title := "Observability of a Hurwitz system through the Lyapunov equation")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ be Hurwitz
    (\cref{def:stability-isHurwitz}), let $C \in \mathbb{R}^{p\times n}$ and $T > 0$, and let
    $W \in \mathbb{R}^{n\times n}$ satisfy
    \[
    A^{\mathsf T} W + WA = -C^{\mathsf T} C .
    \]
    Then $\dot x = Ax$, $y = Cx$ is observable on $[0, T]$ (\cref{def:observableOn}) if and only
    if $W$ is positive definite.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~14.10, the clause for Hurwitz $A$.
  -/)
  (proof := /-- Since $A$ is Hurwitz, $W = W_{o,\infty}$, the infinite-horizon observability
    Gramian (\cref{thm:eq-obsGramianInf-of-lyapunov}), and $W_{o,\infty}$ is positive definite if
    and only if $W_o(0, T')$ is positive definite for every $T' > 0$
    (\cref{thm:obsGramianInf-posDef-iff-forall-obsGramian-posDef}). For each $T' > 0$,
    $W_o(0, T') > 0$ is observability on $[0, T']$ (Theorem~14.2), and this does not depend on
    $T' > 0$ (\cref{thm:forall-observableOn-iff-rank-observabilityMatrix}); so the condition is
    observability on $[0, T]$. -/)]
theorem observableOn_iff_posDef_of_isHurwitz {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (T : ℝ) (hT : 0 < T) (hA : IsHurwitz A)
    (W : Matrix (Fin n) (Fin n) ℝ) (hW : Aᵀ * W + W * A = -(Cᵀ * C)) :
    ObservableOn A C T ↔ W.PosDef :=
  (observability_tfae A C T hT).2 hA W hW

end PartsB

end PartsB

section PartsC

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix

variable {n m p : ℕ}
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

section PartsC

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix

variable {n m p : ℕ}
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-! ## The chapter 14 results, one theorem per part (discrete time, duality, time-varying)

Each theorem below is one part of one of George's results above (discrete-time observability,
Definition 14.6, Theorem 14.11 and Example 14.12; duality, Theorem 14.12 and Proposition 14.10;
the reconstruction formula of a time-varying system, Theorem 14.5), stated as he states it and
proved from it. The time reversal `𝒥`, George's `let Jr := fun v t => v (T - t)`, is written out
as `fun t => v (T - t)`, and the set reachable by admissible inputs, George's
`{x | ∃ v, Admissible T v ∧ … = x}`, as the image `f '' {v | Admissible T v}`; both are the same
by definition. The two parts of Example 14.12 on an invertible `A` have no bundle in George's
library (his `invertible_obs_notions` is proved in the chapter file), so they are proved here. -/

-- Observable in N steps, through the discrete-time state
/-- `x(t+1) = Ax(t)`, `y(t) = Cx(t)` is observable in `N` steps (`ObservableIn`) if and only if two
initial states whose zero-input solutions (`dtState` with `B = 0`) give the same outputs
`y(0), …, y(N-1)` are equal.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 14.6. -/
@[blueprint "thm:observableIn-iff-dtState"
  (title := "Observability in N steps through the state")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$ and
    $N \in \mathbb{N}$. For $x_0 \in \mathbb{R}^n$ let $x(\cdot\,; x_0)$ be the solution of
    $x(t+1) = Ax(t) + Bu(t)$ with $B = 0 \in \mathbb{R}^{n\times 1}$, $u = 0$ and $x(0) = x_0$.
    The system $x(t+1) = Ax(t)$, $y(t) = Cx(t)$ is observable in $N$ steps
    (\cref{def:observableIn}) if and only if for all $x_0, x_0' \in \mathbb{R}^n$,
    \[
    Cx(t; x_0) = Cx(t; x_0') \text{ for every } t < N \implies x_0 = x_0' .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~14.6.
  -/)
  (proof := /-- With zero input the solution is $x(t; x_0) = A^tx_0$, by induction on $t$; with
    this the condition is the definition. -/)]
theorem observableIn_iff_dtState (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (N : ℕ) :
    ObservableIn A C N ↔ ∀ x x' : Fin n → ℝ,
      (∀ t < N, C *ᵥ dtState A (0 : Matrix (Fin n) (Fin 1) ℝ) x (fun _ => 0) t =
        C *ᵥ dtState A (0 : Matrix (Fin n) (Fin 1) ℝ) x' (fun _ => 0) t) → x = x' :=
  (dt_obs_defs A C N).1

-- Reconstructible in N steps, through the discrete-time state
/-- `x(t+1) = Ax(t)`, `y(t) = Cx(t)` is reconstructible in `N` steps (`ReconstructibleIn`) if and
only if two initial states whose zero-input solutions (`dtState` with `B = 0`) give the same
outputs `y(0), …, y(N-1)` have the same state `x(N)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 14.6. -/
@[blueprint "thm:reconstructibleIn-iff-dtState"
  (title := "Reconstructibility in N steps through the state")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$ and
    $N \in \mathbb{N}$. For $x_0 \in \mathbb{R}^n$ let $x(\cdot\,; x_0)$ be the solution of
    $x(t+1) = Ax(t) + Bu(t)$ with $B = 0 \in \mathbb{R}^{n\times 1}$, $u = 0$ and $x(0) = x_0$.
    The system $x(t+1) = Ax(t)$, $y(t) = Cx(t)$ is reconstructible in $N$ steps
    (\cref{def:reconstructibleIn}) if and only if for all $x_0, x_0' \in \mathbb{R}^n$,
    \[
    Cx(t; x_0) = Cx(t; x_0') \text{ for every } t < N \implies x(N; x_0) = x(N; x_0') .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~14.6.
  -/)
  (proof := /-- With zero input the solution is $x(t; x_0) = A^tx_0$, by induction on $t$; with
    this the condition is the definition. -/)]
theorem reconstructibleIn_iff_dtState (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (N : ℕ) :
    ReconstructibleIn A C N ↔ ∀ x x' : Fin n → ℝ,
      (∀ t < N, C *ᵥ dtState A (0 : Matrix (Fin n) (Fin 1) ℝ) x (fun _ => 0) t =
        C *ᵥ dtState A (0 : Matrix (Fin n) (Fin 1) ℝ) x' (fun _ => 0) t) →
      dtState A (0 : Matrix (Fin n) (Fin 1) ℝ) x (fun _ => 0) N =
        dtState A (0 : Matrix (Fin n) (Fin 1) ℝ) x' (fun _ => 0) N :=
  (dt_obs_defs A C N).2

-- Observable in N steps iff rank 𝒪_N = n
/-- `x(t+1) = Ax(t)`, `y(t) = Cx(t)` is observable in `N` steps (`ObservableIn`) if and only if the
`N`-step observability matrix `𝒪_N` (`obsMatrixN`) has rank `n`. For `N = n` this is the
discrete-time reading of ControlLib's `isObservable_iff_observabilityMatrix_rank_eq`, stated
there for the algebraic `IsObservable`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 14.11. -/
@[blueprint "thm:observableIn-iff-rank-obsMatrixN"
  (title := "Discrete time: observable in N steps iff rank O_N = n")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$ and
    $N \in \mathbb{N}$. The system $x(t+1) = Ax(t)$, $y(t) = Cx(t)$ is observable in $N$ steps
    (\cref{def:observableIn}) if and only if
    \[
    \operatorname{rank}\,\mathcal{O}_N = n ,
    \]
    where $\mathcal{O}_N$ is the $N$-step observability matrix (\cref{def:obsMatrixN}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~14.11.
  -/)
  (proof := /-- $\mathcal{O}_N x$ stacks $Cx, CAx, \dots, CA^{N-1}x$. By linearity, observability
    in $N$ steps says that $\mathcal{O}_N x = 0$ only for $x = 0$, that is,
    $\mathcal{N}(\mathcal{O}_N) = \{0\}$; a matrix with $n$ columns has trivial null space if
    and only if its rank is $n$. -/)]
theorem observableIn_iff_rank_obsMatrixN (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (N : ℕ) :
    ObservableIn A C N ↔ (obsMatrixN A C N).rank = n :=
  (dt_observable_iff A C).1 N

-- The unobservable subspace is nonincreasing in N
/-- For `N ≤ N'`, the null space of the `N'`-step observability matrix `𝒪_{N'}` is contained in
that of `𝒪_N` (`obsMatrixN`): more samples leave fewer states unobservable.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 14.11. -/
@[blueprint "thm:ker-obsMatrixN-antitone"
  (title := "The unobservable subspace is nonincreasing in N")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$ and
    $N \le N'$. Then the null spaces of the $N'$- and $N$-step observability matrices
    (\cref{def:obsMatrixN}) satisfy
    \[
    \mathcal{N}(\mathcal{O}_{N'}) \subseteq \mathcal{N}(\mathcal{O}_N).
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~14.11.
  -/)
  (proof := /-- $\mathcal{O}_{N'}x = 0$ says $CA^kx = 0$ for every $k < N'$, in particular for
    every $k < N$, which is $\mathcal{O}_N x = 0$. -/)]
theorem ker_obsMatrixN_antitone (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (N N' : ℕ) (hN : N ≤ N') :
    LinearMap.ker (obsMatrixN A C N').mulVecLin ≤ LinearMap.ker (obsMatrixN A C N).mulVecLin :=
  (dt_observable_iff A C).2.1 N N' hN

-- The unobservable subspace is constant for N ≥ n
/-- For `N ≥ n`, the null space of the `N`-step observability matrix `𝒪_N` equals that of `𝒪_n`
(`obsMatrixN`): the unobservable subspace stops shrinking after `n` steps.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 14.11. -/
@[blueprint "thm:ker-obsMatrixN-eq-of-le"
  (title := "The unobservable subspace is constant for N ≥ n")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$ and
    $N \ge n$. Then the $N$-step observability matrix (\cref{def:obsMatrixN}) has the same null
    space as the $n$-step one:
    \[
    \mathcal{N}(\mathcal{O}_N) = \mathcal{N}(\mathcal{O}_n).
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~14.11.
  -/)
  (proof := /-- $\mathcal{N}(\mathcal{O}_N) \subseteq \mathcal{N}(\mathcal{O}_n)$ by
    \cref{thm:ker-obsMatrixN-antitone}. Conversely, if $CA^kx = 0$ for every $k < n$, then by
    the Cayley--Hamilton theorem each $A^k$, $k \ge n$, is a linear combination of
    $I, A, \dots, A^{n-1}$, so $CA^kx = 0$ for every $k$, in particular for every $k < N$. -/)]
theorem ker_obsMatrixN_eq_of_le (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (N : ℕ) (hN : n ≤ N) :
    LinearMap.ker (obsMatrixN A C N).mulVecLin = LinearMap.ker (obsMatrixN A C n).mulVecLin :=
  (dt_observable_iff A C).2.2.1 N hN

-- Observable in some number of steps iff rank 𝒪(A, C) = n
/-- `x(t+1) = Ax(t)`, `y(t) = Cx(t)` is observable in some number `N` of steps (`ObservableIn`) if
and only if the observability matrix `𝒪(A, C)` has rank `n`. ControlLib's
`isObservable_iff_observabilityMatrix_rank_eq` gives the same rank condition for the algebraic
`IsObservable`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 14.11. -/
@[blueprint "thm:exists-observableIn-iff-rank-observabilityMatrix"
  (title := "Discrete time: observable in some number of steps iff rank O(A, C) = n")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $C \in \mathbb{R}^{p\times n}$. There
    is $N \in \mathbb{N}$ such that the system $x(t+1) = Ax(t)$, $y(t) = Cx(t)$ is observable in
    $N$ steps (\cref{def:observableIn}) if and only if
    \[
    \operatorname{rank}\,\mathcal{O}(A, C) = n ,
    \]
    where $\mathcal{O}(A, C)$ is the observability matrix (\cref{def:observabilityMatrix}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~14.11.
  -/)
  (proof := /-- The $n$-step matrix $\mathcal{O}_n$ (\cref{def:obsMatrixN}) is
    $\mathcal{O}(A, C)$. If the system is observable in $N$ steps, then
    $\mathcal{N}(\mathcal{O}_N) = \{0\}$ (\cref{thm:observableIn-iff-rank-obsMatrixN}); by the
    Cayley--Hamilton theorem $\mathcal{N}(\mathcal{O}_n) \subseteq \mathcal{N}(\mathcal{O}_N)$
    (\cref{thm:ker-obsMatrixN-eq-of-le}), so $\mathcal{N}(\mathcal{O}(A, C)) = \{0\}$, i.e.\
    $\operatorname{rank}\,\mathcal{O}(A, C) = n$. Conversely, rank $n$ gives observability in
    $N = n$ steps. -/)]
theorem exists_observableIn_iff_rank_observabilityMatrix (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    (∃ N, ObservableIn A C N) ↔ (observabilityMatrix A C).rank = n :=
  (dt_observable_iff A C).2.2.2.1

-- If rank 𝒪(A, C) = n, then n steps suffice
/-- If the observability matrix `𝒪(A, C)` has rank `n`, then `x(t+1) = Ax(t)`, `y(t) = Cx(t)` is
observable in `n` steps (`ObservableIn`). ControlLib's
`isObservable_iff_observabilityMatrix_rank_eq` is the same rank condition for the algebraic
`IsObservable`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 14.11. -/
@[blueprint "thm:observableIn-of-rank-observabilityMatrix"
  (title := "Discrete time: if rank O(A, C) = n, then n steps suffice")
  (latexEnv := "corollary")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $C \in \mathbb{R}^{p\times n}$, and
    suppose the observability matrix (\cref{def:observabilityMatrix}) has
    $\operatorname{rank}\,\mathcal{O}(A, C) = n$. Then the system $x(t+1) = Ax(t)$,
    $y(t) = Cx(t)$ is observable in $n$ steps (\cref{def:observableIn}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~14.11.
  -/)
  (proof := /-- The $n$-step matrix $\mathcal{O}_n$ (\cref{def:obsMatrixN}) is
    $\mathcal{O}(A, C)$, so $\operatorname{rank}\,\mathcal{O}_n = n$, and observability in $n$
    steps follows from \cref{thm:observableIn-iff-rank-obsMatrixN}. -/)]
theorem observableIn_of_rank_observabilityMatrix (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (h : (observabilityMatrix A C).rank = n) :
    ObservableIn A C n :=
  (dt_observable_iff A C).2.2.2.2.2 h

-- Invertible A: reconstructibility forces a trivial unobservable subspace
/-- If `A` is invertible and `x(t+1) = Ax(t)`, `y(t) = Cx(t)` is reconstructible in `N` steps
(`ReconstructibleIn`), then the `N`-step observability matrix `𝒪_N` (`obsMatrixN`) has trivial
null space.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Example 14.12. -/
@[blueprint "thm:ker-obsMatrixN-eq-bot-of-reconstructibleIn"
  (title := "Invertible A: reconstructibility needs a trivial unobservable subspace")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ be invertible, $C \in \mathbb{R}^{p\times n}$
    and $N \in \mathbb{N}$. If the system $x(t+1) = Ax(t)$, $y(t) = Cx(t)$ is reconstructible in
    $N$ steps (\cref{def:reconstructibleIn}), then
    \[
    \mathcal{N}(\mathcal{O}_N) = \{0\} ,
    \]
    where $\mathcal{O}_N$ is the $N$-step observability matrix (\cref{def:obsMatrixN}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Example~14.12.
  -/)
  (proof := /-- $A^N$ is invertible, so $\mathcal{N}(A^N) = \{0\}$, and reconstructibility in $N$
    steps gives $\mathcal{N}(\mathcal{O}_N) \subseteq \mathcal{N}(A^N)$
    (\cref{thm:dt-reconstructible-iff}). -/)]
theorem ker_obsMatrixN_eq_bot_of_reconstructibleIn (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (hA : IsUnit A.det) (N : ℕ) (h : ReconstructibleIn A C N) :
    LinearMap.ker (obsMatrixN A C N).mulVecLin = ⊥ := by
  have hAN : IsUnit (A ^ N).det := by rw [det_pow]; exact hA.pow N
  have hker : LinearMap.ker (A ^ N).mulVecLin = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    exact Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 hAN)
  rw [← le_bot_iff, ← hker]
  exact (dt_reconstructible_iff A C N).1 h

-- Invertible A: reconstructible iff observable
/-- If `A` is invertible, `x(t+1) = Ax(t)`, `y(t) = Cx(t)` is reconstructible in `N` steps
(`ReconstructibleIn`) if and only if it is observable in `N` steps (`ObservableIn`), as in
continuous time.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Example 14.12. -/
@[blueprint "thm:reconstructibleIn-iff-observableIn"
  (title := "Invertible A: reconstructible iff observable")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ be invertible, $C \in \mathbb{R}^{p\times n}$
    and $N \in \mathbb{N}$. The system $x(t+1) = Ax(t)$, $y(t) = Cx(t)$ is reconstructible in $N$
    steps (\cref{def:reconstructibleIn}) if and only if it is observable in $N$ steps
    (\cref{def:observableIn}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Example~14.12.
  -/)
  (proof := /-- If $x(0)$ is determined by the samples, so is $x(N) = A^Nx(0)$. Conversely, if
    $A^Nx_0 = A^Nx_0'$ then $x_0 = x_0'$, since $A^N$ is invertible. -/)]
theorem reconstructibleIn_iff_observableIn (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (hA : IsUnit A.det) (N : ℕ) :
    ReconstructibleIn A C N ↔ ObservableIn A C N := by
  have hAN : IsUnit (A ^ N).det := by rw [det_pow]; exact hA.pow N
  have hinj := Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 hAN)
  exact ⟨fun h x x' hx => hinj (h x x' hx), fun h x x' hx => by rw [h x x' hx]⟩

-- Duality: the unobservable subspace is orthogonal to the dual reachable subspace
/-- The null space of the observability matrix `𝒪(A, C)` is the orthogonal complement (for the dot
product) of the range of the controllability matrix `𝒞(Aᵀ, Cᵀ)` of the dual pair. ControlLib's
`unobservableSubspace` and the transpose lemma `controllabilityMatrix_transpose` are stated over
`ℂ` only.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 14.12. -/
@[blueprint "thm:ker-observabilityMatrix-eq-orthogonal-range-controllabilityMatrix"
  (title := "Duality: unobservable and reachable subspaces")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $C \in \mathbb{R}^{p\times n}$. Then
    \[
    \mathcal{N}\bigl(\mathcal{O}(A, C)\bigr)
    = \{x \in \mathbb{R}^n : z^{\mathsf T} x = 0 \text{ for every }
    z \in \mathcal{R}(\mathcal{C}(A^{\mathsf T}, C^{\mathsf T}))\}
    = \mathcal{R}\bigl(\mathcal{C}(A^{\mathsf T}, C^{\mathsf T})\bigr)^\perp
    \]
    (\cref{def:observabilityMatrix}, \cref{def:controllabilityMatrix}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~14.12(iii).
  -/)
  (proof := /-- By \cref{thm:obsMatrix-transpose},
    $\mathcal{C}(A^{\mathsf T}, C^{\mathsf T}) = \mathcal{O}^{\mathsf T}$ with
    $\mathcal{O} = \mathcal{O}(A, C)$, and $(\mathcal{O}^{\mathsf T}w)^{\mathsf T}x
    = w^{\mathsf T}\mathcal{O}x$. If $\mathcal{O}x = 0$ this vanishes for every $w$. Conversely,
    taking $w = \mathcal{O}x$ gives $(\mathcal{O}x)^{\mathsf T}(\mathcal{O}x) = 0$, so
    $\mathcal{O}x = 0$. -/)]
theorem ker_observabilityMatrix_eq_orthogonal_range_controllabilityMatrix
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    (LinearMap.ker (observabilityMatrix A C).mulVecLin : Set (Fin n → ℝ)) =
      {x | ∀ z ∈ LinearMap.range (controllabilityMatrix Aᵀ Cᵀ).mulVecLin, z ⬝ᵥ x = 0} :=
  (duality A C).2.2.1

-- Time reversal preserves admissible signals
/-- For `T > 0`, the time reversal `𝒥v = (t ↦ v(T - t))` of an admissible signal `v` on `[0, T]`
is admissible.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 14.10. -/
@[blueprint "thm:admissible-comp-sub-left"
  (title := "Time reversal preserves admissible signals")
  (latexEnv := "lemma")
  (statement := /-- Let $T > 0$ and let $v : \mathbb{R} \to \mathbb{R}^p$ be admissible on
    $[0, T]$ (\cref{def:admissible}). Then its time reversal
    $\mathcal J v$, $(\mathcal J v)(t) = v(T - t)$, is admissible on $[0, T]$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~14.10.
  -/)
  (proof := /-- The map $t \mapsto T - t$ carries $[0, T)$ onto $(0, T]$ and preserves Lebesgue
    measure, so $\mathcal J v$ is square integrable on $[0, T)$, hence on $(0, T]$, which differs
    from $[0, T)$ by a null set. -/)]
theorem Admissible.comp_sub_left {T : ℝ} (hT : 0 < T) {v : ℝ → Fin p → ℝ}
    (hv : Admissible T v) :
    Admissible T (fun t => v (T - t)) :=
  (adjoint_duality (0 : Matrix (Fin 0) (Fin 0) ℝ) (0 : Matrix (Fin p) (Fin 0) ℝ) T hT).1 v hv

-- Time reversal is an isometry
/-- For `T > 0` and admissible signals `v`, `w` on `[0, T]`,
`∫₀ᵀ v(T - t)ᵀw(T - t) dt = ∫₀ᵀ v(t)ᵀw(t) dt`: the time reversal `𝒥` preserves the inner product
of `𝒰_T`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 14.10. -/
@[blueprint "thm:intervalIntegral-comp-sub-left-dotProduct-comp-sub-left"
  (title := "Time reversal is an isometry")
  (latexEnv := "lemma")
  (statement := /-- Let $T > 0$ and let $v, w : \mathbb{R} \to \mathbb{R}^p$ be admissible on
    $[0, T]$ (\cref{def:admissible}). Then
    \[
    \int_0^T v(T - t)^{\mathsf T} w(T - t)\,dt = \int_0^T v(t)^{\mathsf T} w(t)\,dt ,
    \]
    that is, $\langle \mathcal J v, \mathcal J w\rangle = \langle v, w\rangle$ for the time
    reversal $(\mathcal J v)(t) = v(T - t)$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~14.10.
  -/)
  (proof := /-- Substitute $s = T - t$, which maps $[0, T]$ onto itself. -/)]
theorem intervalIntegral_comp_sub_left_dotProduct_comp_sub_left {T : ℝ} (hT : 0 < T)
    {v w : ℝ → Fin p → ℝ} (hv : Admissible T v) (hw : Admissible T w) :
    ∫ t in (0)..T, v (T - t) ⬝ᵥ w (T - t) = ∫ t in (0)..T, v t ⬝ᵥ w t :=
  (adjoint_duality (0 : Matrix (Fin 0) (Fin 0) ℝ) (0 : Matrix (Fin p) (Fin 0) ℝ) T hT).2.1
    v w hv hw

-- Time reversal is self-adjoint
/-- For `T > 0` and admissible signals `v`, `w` on `[0, T]`,
`∫₀ᵀ v(T - t)ᵀw(t) dt = ∫₀ᵀ v(t)ᵀw(T - t) dt`: the time reversal `𝒥` is its own adjoint on `𝒰_T`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 14.10. -/
@[blueprint "thm:intervalIntegral-comp-sub-left-dotProduct"
  (title := "Time reversal is self-adjoint")
  (latexEnv := "lemma")
  (statement := /-- Let $T > 0$ and let $v, w : \mathbb{R} \to \mathbb{R}^p$ be admissible on
    $[0, T]$ (\cref{def:admissible}). Then
    \[
    \int_0^T v(T - t)^{\mathsf T} w(t)\,dt = \int_0^T v(t)^{\mathsf T} w(T - t)\,dt ,
    \]
    that is, $\langle \mathcal J v, w\rangle = \langle v, \mathcal J w\rangle$ for the time
    reversal $(\mathcal J v)(t) = v(T - t)$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~14.10.
  -/)
  (proof := /-- Substitute $s = T - t$, which maps $[0, T]$ onto itself. -/)]
theorem intervalIntegral_comp_sub_left_dotProduct {T : ℝ} (hT : 0 < T) {v w : ℝ → Fin p → ℝ}
    (hv : Admissible T v) (hw : Admissible T w) :
    ∫ t in (0)..T, v (T - t) ⬝ᵥ w t = ∫ t in (0)..T, v t ⬝ᵥ w (T - t) :=
  (adjoint_duality (0 : Matrix (Fin 0) (Fin 0) ℝ) (0 : Matrix (Fin p) (Fin 0) ℝ) T hT).2.2.2.1
    v w hv hw

-- Time reversal maps continuous signals to continuous signals
/-- For `T > 0`, the time reversal `t ↦ y(T - t)` of a signal continuous on `[0, T]` is continuous
on `[0, T]`: `𝒥` maps `𝒴_T` into itself.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 14.10. -/
@[blueprint "thm:continuousOn-comp-sub-left-Icc"
  (title := "Time reversal preserves continuous signals")
  (latexEnv := "lemma")
  (statement := /-- Let $T > 0$ and let $y : \mathbb{R} \to \mathbb{R}^p$ be continuous on
    $[0, T]$. Then $t \mapsto y(T - t)$ is continuous on $[0, T]$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~14.10.
  -/)
  (proof := /-- $t \mapsto T - t$ is continuous and maps $[0, T]$ into itself. -/)]
theorem continuousOn_comp_sub_left_Icc {T : ℝ} (hT : 0 < T) {y : ℝ → Fin p → ℝ}
    (hy : ContinuousOn y (Set.Icc 0 T)) :
    ContinuousOn (fun t => y (T - t)) (Set.Icc 0 T) :=
  (adjoint_duality (0 : Matrix (Fin 0) (Fin 0) ℝ) (0 : Matrix (Fin p) (Fin 0) ℝ) T
    hT).2.2.2.2.2.1 y hy

-- Time reversal maps continuous signals onto continuous signals
/-- For `T > 0`, every signal `y` continuous on `[0, T]` is the time reversal `t ↦ w(T - t)` of a
signal `w` continuous on `[0, T]`: `𝒥` maps `𝒴_T` onto itself.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 14.10. -/
@[blueprint "thm:exists-continuousOn-comp-sub-left-eq"
  (title := "Time reversal is onto the continuous signals")
  (latexEnv := "lemma")
  (statement := /-- Let $T > 0$ and let $y : \mathbb{R} \to \mathbb{R}^p$ be continuous on
    $[0, T]$. Then there is $w : \mathbb{R} \to \mathbb{R}^p$, continuous on $[0, T]$, with
    $w(T - t) = y(t)$ for every $t \in \mathbb{R}$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~14.10.
  -/)
  (proof := /-- Take $w(t) = y(T - t)$, continuous on $[0, T]$ by
    \cref{thm:continuousOn-comp-sub-left-Icc}; then $w(T - t) = y(T - (T - t)) = y(t)$. -/)]
theorem exists_continuousOn_comp_sub_left_eq {T : ℝ} (hT : 0 < T) {y : ℝ → Fin p → ℝ}
    (hy : ContinuousOn y (Set.Icc 0 T)) :
    ∃ w : ℝ → Fin p → ℝ, ContinuousOn w (Set.Icc 0 T) ∧ (fun t => w (T - t)) = y :=
  (adjoint_duality (0 : Matrix (Fin 0) (Fin 0) ℝ) (0 : Matrix (Fin p) (Fin 0) ℝ) T
    hT).2.2.2.2.2.2.1 y hy

-- The adjoint of the dual reachability operator is the reversed observability operator
/-- The adjoint `L̃_r^*` (`reachAdj Aᵀ Cᵀ T`) of the reachability operator of the dual pair
`(Aᵀ, Cᵀ)` is the time reversal of the observability operator `𝓛_o` (`obsOp A C`):
`(L̃_r^* z)(t) = (𝓛_o z)(T - t) = Ce^{A(T-t)}z`, that is, `L̃_r^* = 𝒥𝓛_o`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 14.10. -/
@[blueprint "thm:reachAdj-transpose-eq-obsOp"
  (title := "Duality through the adjoint")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$ and
    $T > 0$. Let $\mathcal L_o$ be the observability operator of $(A, C)$
    (\cref{def:obsOp}) and $\tilde{\mathcal L}_r^*$ the adjoint of the reachability operator of
    the dual pair $(A^{\mathsf T}, C^{\mathsf T})$ on $[0, T]$ (\cref{def:reachAdj}). Then for
    every $z \in \mathbb{R}^n$ and $t \in \mathbb{R}$,
    \[
    (\tilde{\mathcal L}_r^* z)(t) = (\mathcal L_o z)(T - t) = Ce^{A(T-t)}z ,
    \]
    that is, $\tilde{\mathcal L}_r^* = \mathcal J\mathcal L_o$ with $\mathcal J$ the time
    reversal $(\mathcal J v)(t) = v(T - t)$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~14.10.
  -/)
  (proof := /-- By definition $(\tilde{\mathcal L}_r^* z)(t) = (C^{\mathsf T})^{\mathsf T}
    \bigl(e^{A^{\mathsf T}(T-t)}\bigr)^{\mathsf T} z = Ce^{A(T-t)}z$, using
    $\bigl(e^{A^{\mathsf T} s}\bigr)^{\mathsf T} = e^{As}$. -/)]
theorem reachAdj_transpose_eq_obsOp (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (T : ℝ) (hT : 0 < T) (z : Fin n → ℝ) (t : ℝ) :
    reachAdj Aᵀ Cᵀ T z t = obsOp A C z (T - t) :=
  (adjoint_duality A C T hT).2.2.2.2.2.2.2.2.1 z t

-- Null space of the observability operator through the dual adjoint
/-- The states `x` with zero output `𝓛_o x = Ce^{At}x` on `[0, T]` (`obsOp`) are exactly the
vectors `z` with `L̃_r^* z = 0` almost everywhere on `(0, T]`, where `L̃_r^*` (`reachAdj Aᵀ Cᵀ T`)
is the adjoint of the reachability operator of the dual pair: `𝓝(𝓛_o) = 𝓝(L̃_r^*)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 14.10. -/
@[blueprint "thm:ker-obsOp-eq-ker-reachAdj-transpose"
  (title := "Null space of the observability operator")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$ and
    $T > 0$, let $\mathcal L_o$ be the observability operator of $(A, C)$ (\cref{def:obsOp}) and
    $\tilde{\mathcal L}_r^*$ the adjoint of the reachability operator of
    $(A^{\mathsf T}, C^{\mathsf T})$ on $[0, T]$ (\cref{def:reachAdj}). Then
    \[
    \{x \in \mathbb{R}^n : (\mathcal L_o x)(t) = 0 \text{ for every } t \in [0, T]\}
    = \{z \in \mathbb{R}^n : (\tilde{\mathcal L}_r^* z)(t) = 0 \text{ for almost every }
    t \in (0, T]\} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~14.10.
  -/)
  (proof := /-- By \cref{thm:reachAdj-transpose-eq-obsOp},
    $(\tilde{\mathcal L}_r^* z)(t) = (\mathcal L_o z)(T - t)$, and $t \mapsto T - t$ maps
    $(0, T]$ into $[0, T]$; so the inclusion $\subseteq$ holds. Conversely,
    $\tilde{\mathcal L}_r^* z$ is continuous, and a continuous function vanishing almost
    everywhere on $(0, T]$ vanishes on $[0, T]$ ($T > 0$); evaluate at $T - t$. -/)]
theorem ker_obsOp_eq_ker_reachAdj_transpose (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (T : ℝ) (hT : 0 < T) :
    {x : Fin n → ℝ | ∀ t ∈ Set.Icc 0 T, obsOp A C x t = 0} =
      {z | reachAdj Aᵀ Cᵀ T z =ᵐ[volume.restrict (Set.Ioc 0 T)] 0} :=
  (adjoint_duality A C T hT).2.2.2.2.2.2.2.2.2.2.1

-- The observability operator is injective iff the dual reachability operator is onto
/-- `𝓛_o x = Ce^{At}x` (`obsOp`) vanishes on `[0, T]` only for `x = 0` if and only if the
reachability operator `L̃_r` (`reachOp Aᵀ Cᵀ T`) of the dual pair maps the admissible inputs onto
`ℝⁿ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 14.10. -/
@[blueprint "thm:obsOp-injective-iff-image-reachOp-transpose-eq-univ"
  (title := "Injectivity of the observability operator through duality")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$ and
    $T > 0$, let $\mathcal L_o$ be the observability operator of $(A, C)$ (\cref{def:obsOp}),
    $\mathcal U_T$ the set of admissible inputs on $[0, T]$ (\cref{def:admissible}) and
    $\tilde{\mathcal L}_r$ the reachability operator of $(A^{\mathsf T}, C^{\mathsf T})$ on
    $[0, T]$ (\cref{def:reachOp}). Then
    \[
    \bigl((\mathcal L_o x)(t) = 0 \text{ for every } t \in [0, T] \implies x = 0\bigr)
    \text{ for every } x \in \mathbb{R}^n
    \iff \tilde{\mathcal L}_r(\mathcal U_T) = \mathbb{R}^n .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~14.10.
  -/)
  (proof := /-- The left side is observability of $(A, C)$ on $[0, T]$
    (\cref{def:observableOn}), which is controllability of $(A^{\mathsf T}, C^{\mathsf T})$ on
    $[0, T]$ (\cref{thm:observableOn-iff-controllableOn}), which is
    $\tilde{\mathcal L}_r(\mathcal U_T) = \mathbb{R}^n$
    (\cref{thm:controllableOn-iff-image-reachOp-eq-univ}). -/)]
theorem obsOp_injective_iff_image_reachOp_transpose_eq_univ (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (T : ℝ) (hT : 0 < T) :
    (∀ x : Fin n → ℝ, (∀ t ∈ Set.Icc 0 T, obsOp A C x t = 0) → x = 0) ↔
      reachOp Aᵀ Cᵀ T '' {v | Admissible T v} = Set.univ :=
  (adjoint_duality A C T hT).2.2.2.2.2.2.2.2.2.2.2.2

-- Time-varying reconstruction recovers the initial state
/-- If `ẋ = A(t)x`, `y = C(t)x` (`A`, `C` piecewise continuous on `[t₀, t₁]`, `t₀ < t₁`) is
observable on `[t₀, t₁]` (`LTVObservableOn`), then
`W_o(t₀, t₁)⁻¹ ∫_{t₀}^{t₁} Φ(t, t₀)ᵀC(t)ᵀy(t) dt` (`ltvObsGramian`, `stm`) recovers `x(t₀) = x₀`
from the output `y(t) = C(t)Φ(t, t₀)x₀`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 14.5. -/
@[blueprint "thm:ltv-reconstruct-output"
  (title := "Reconstruction of the initial state of a time-varying system")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ and
    $C : \mathbb{R} \to \mathbb{R}^{p\times n}$ be piecewise continuous on $[t_0, t_1]$
    (\cref{def:isPiecewiseContinuousOn}), $t_0 < t_1$, let $\Phi$ be the state transition matrix
    of $A$ (\cref{def:stm}) and $W_o(t_0, t_1)$ the observability Gramian
    (\cref{def:ltvObsGramian}), and suppose $\dot x = A(t)x$, $y = C(t)x$ is observable on
    $[t_0, t_1]$ (\cref{def:ltvObservableOn}). Then for every $x_0 \in \mathbb{R}^n$,
    \[
    W_o(t_0, t_1)^{-1}\int_{t_0}^{t_1}\Phi(t, t_0)^{\mathsf T} C(t)^{\mathsf T}
    C(t)\Phi(t, t_0)x_0\,dt = x_0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~14.5.
  -/)
  (proof := /-- The integral is $W_o(t_0, t_1)x_0$, and $W_o(t_0, t_1)$ is invertible
    (\cref{thm:ltvObservableOn-iff-ltvObsGramian}). -/)]
theorem ltv_reconstruct_output (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (hA : IsPiecewiseContinuousOn (Set.Icc t₀ t₁) A)
    (hC : IsPiecewiseContinuousOn (Set.Icc t₀ t₁) C) (ho : LTVObservableOn A C t₀ t₁)
    (x₀ : Fin n → ℝ) :
    (ltvObsGramian A C t₀ t₁)⁻¹ *ᵥ
        ∫ t in t₀..t₁, (stm A t t₀)ᵀ *ᵥ ((C t)ᵀ *ᵥ (C t *ᵥ (stm A t t₀ *ᵥ x₀))) = x₀ :=
  (ltv_reconstruct A C ht hA hC ho).1 x₀

-- Time-varying reconstruction is a least-squares estimate
/-- If `ẋ = A(t)x`, `y = C(t)x` is observable on `[t₀, t₁]` (`LTVObservableOn`), then for every
record `y` piecewise continuous on `[t₀, t₁]` (not necessarily an output of the system), the
estimate `x̂ = W_o(t₀, t₁)⁻¹ ∫_{t₀}^{t₁} Φ(t, t₀)ᵀC(t)ᵀy(t) dt` minimizes
`J(x) = ∫_{t₀}^{t₁} ‖y(t) - C(t)Φ(t, t₀)x‖₂² dt`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 14.5. -/
@[blueprint "thm:ltv-reconstruct-le"
  (title := "Least-squares reconstruction for a time-varying system")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ and
    $C : \mathbb{R} \to \mathbb{R}^{p\times n}$ be piecewise continuous on $[t_0, t_1]$
    (\cref{def:isPiecewiseContinuousOn}), $t_0 < t_1$, let $\Phi$ be the state transition matrix
    of $A$ (\cref{def:stm}) and $W_o(t_0, t_1)$ the observability Gramian
    (\cref{def:ltvObsGramian}), and suppose $\dot x = A(t)x$, $y = C(t)x$ is observable on
    $[t_0, t_1]$ (\cref{def:ltvObservableOn}). Let $y : \mathbb{R} \to \mathbb{R}^p$ be
    piecewise continuous on $[t_0, t_1]$, and let
    \[
    \hat x = W_o(t_0, t_1)^{-1}\int_{t_0}^{t_1}\Phi(t, t_0)^{\mathsf T} C(t)^{\mathsf T} y(t)\,dt ,
    \qquad
    J(x) = \int_{t_0}^{t_1}\bigl(y(t) - C(t)\Phi(t, t_0)x\bigr)^{\mathsf T}
    \bigl(y(t) - C(t)\Phi(t, t_0)x\bigr)\,dt .
    \]
    Then $J(\hat x) \le J(x)$ for every $x \in \mathbb{R}^n$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~14.5.
  -/)
  (proof := /-- Let $a(t) = y(t) - C(t)\Phi(t, t_0)\hat x$. Then
    $\int_{t_0}^{t_1}\Phi(t, t_0)^{\mathsf T} C(t)^{\mathsf T} a(t)\,dt
    = W_o\hat x - W_o\hat x = 0$, using
    $\int\Phi^{\mathsf T} C^{\mathsf T} C\Phi x\,dt = W_o(t_0, t_1)x$. Hence the cross term
    vanishes in
    \[
    J(x) = J(\hat x) + \int_{t_0}^{t_1}\bigl\|C(t)\Phi(t, t_0)(x - \hat x)\bigr\|^2\,dt ,
    \]
    and the last integral is nonnegative. -/)]
theorem ltv_reconstruct_le (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (C : ℝ → Matrix (Fin p) (Fin n) ℝ)
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) (hA : IsPiecewiseContinuousOn (Set.Icc t₀ t₁) A)
    (hC : IsPiecewiseContinuousOn (Set.Icc t₀ t₁) C) (ho : LTVObservableOn A C t₀ t₁)
    {y : ℝ → Fin p → ℝ} (hy : IsPiecewiseContinuousOn (Set.Icc t₀ t₁) y) :
    let xh : Fin n → ℝ :=
      (ltvObsGramian A C t₀ t₁)⁻¹ *ᵥ ∫ t in t₀..t₁, (stm A t t₀)ᵀ *ᵥ ((C t)ᵀ *ᵥ y t)
    let J : (Fin n → ℝ) → ℝ := fun x =>
      ∫ t in t₀..t₁, (y t - C t *ᵥ (stm A t t₀ *ᵥ x)) ⬝ᵥ (y t - C t *ᵥ (stm A t t₀ *ᵥ x))
    ∀ x : Fin n → ℝ, J xh ≤ J x :=
  ((ltv_reconstruct A C ht hA hC ho).2 y hy).1

-- The time-varying least-squares estimate is unique
/-- Under the hypotheses of `ltv_reconstruct_le`, the estimate
`x̂ = W_o(t₀, t₁)⁻¹ ∫_{t₀}^{t₁} Φ(t, t₀)ᵀC(t)ᵀy(t) dt` is the only minimizer of
`J(x) = ∫_{t₀}^{t₁} ‖y(t) - C(t)Φ(t, t₀)x‖₂² dt`: `J(x) = J(x̂)` only for `x = x̂`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 14.5. -/
@[blueprint "thm:ltv-reconstruct-unique"
  (title := "The least-squares reconstruction is unique")
  (latexEnv := "lemma")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ and
    $C : \mathbb{R} \to \mathbb{R}^{p\times n}$ be piecewise continuous on $[t_0, t_1]$
    (\cref{def:isPiecewiseContinuousOn}), $t_0 < t_1$, let $\Phi$ be the state transition matrix
    of $A$ (\cref{def:stm}) and $W_o(t_0, t_1)$ the observability Gramian
    (\cref{def:ltvObsGramian}), and suppose $\dot x = A(t)x$, $y = C(t)x$ is observable on
    $[t_0, t_1]$ (\cref{def:ltvObservableOn}). Let $y : \mathbb{R} \to \mathbb{R}^p$ be
    piecewise continuous on $[t_0, t_1]$, and let $\hat x$ and $J$ be as in
    \cref{thm:ltv-reconstruct-le}. If $x \in \mathbb{R}^n$ has $J(x) = J(\hat x)$, then
    $x = \hat x$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~14.5.
  -/)
  (proof := /-- By the decomposition in \cref{thm:ltv-reconstruct-le},
    $J(x) = J(\hat x)$ gives
    $(x - \hat x)^{\mathsf T} W_o(t_0, t_1)(x - \hat x)
    = \int_{t_0}^{t_1}\|C(t)\Phi(t, t_0)(x - \hat x)\|^2\,dt = 0$, so
    $C(t)\Phi(t, t_0)(x - \hat x) = 0$ on $[t_0, t_1]$ outside finitely many points. By
    observability, $x = \hat x$. -/)]
theorem ltv_reconstruct_unique (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (hA : IsPiecewiseContinuousOn (Set.Icc t₀ t₁) A)
    (hC : IsPiecewiseContinuousOn (Set.Icc t₀ t₁) C) (ho : LTVObservableOn A C t₀ t₁)
    {y : ℝ → Fin p → ℝ} (hy : IsPiecewiseContinuousOn (Set.Icc t₀ t₁) y) :
    let xh : Fin n → ℝ :=
      (ltvObsGramian A C t₀ t₁)⁻¹ *ᵥ ∫ t in t₀..t₁, (stm A t t₀)ᵀ *ᵥ ((C t)ᵀ *ᵥ y t)
    let J : (Fin n → ℝ) → ℝ := fun x =>
      ∫ t in t₀..t₁, (y t - C t *ᵥ (stm A t t₀ *ᵥ x)) ⬝ᵥ (y t - C t *ᵥ (stm A t t₀ *ᵥ x))
    ∀ x : Fin n → ℝ, J x = J xh → x = xh :=
  ((ltv_reconstruct A C ht hA hC ho).2 y hy).2

end PartsC

end PartsC

end LinearSystems
