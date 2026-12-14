/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas, Anand Gokhale
-/
module

public import ControlLib.LinearSystems.LTIStability
public import ControlLib.LinearSystems.Controllability.Hautus
public import ControlLib.LinearSystems.Controllability.Reachability
public import ControlLib.LinearSystems.SystemModels
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.RCLike.Basic
public import Architect

/-!
# Controllability of linear systems

Chapter 13 of Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*:
controllability of `ẋ = Ax + Bu` on `[0, T]` with square-integrable inputs; the controllability
Gramian and the minimum-energy input; the Kalman rank test and the Popov–Belevitch–Hautus
eigenvector test; the reachable set and the reachable ellipsoid; the infinite-horizon Gramian
and its Lyapunov equation; controllability of the controllable canonical form and of Jordan forms;
discrete-time reachability; the reachability operator and its adjoint; controllability of
linear time-varying systems.

George Pappas's statements and proofs, copied from LinearSystems. ControlLib's `IsControllable`
(`Controllability/Defs.lean`) is the algebraic rank condition; George's `ControllableOn` is the
continuous-time notion (every state can be steered to every state by an admissible input), and
the results here connect the two. The controllability matrix is ControlLib's
`controllabilityMatrix`, the companion matrix Mathlib's `Matrix.companion`. See the book-port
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

/-- Helper (no book label): a real matrix with `n` rows has rank `n` iff it is onto. -/
lemma rank_eq_iff_surj {ι : Type*} [Fintype ι] (M : Matrix (Fin n) ι ℝ) :
    M.rank = n ↔ ∀ y, ∃ v, M *ᵥ v = y := by
  rw [Matrix.rank]
  constructor
  · intro h y
    have htop : LinearMap.range M.mulVecLin = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by simpa using h)
    obtain ⟨v, hv⟩ := (LinearMap.range_eq_top.mp htop) y
    exact ⟨v, hv⟩
  · intro h
    have htop : LinearMap.range M.mulVecLin = ⊤ :=
      LinearMap.range_eq_top.mpr fun y => by obtain ⟨v, hv⟩ := h y; exact ⟨v, hv⟩
    rw [htop, finrank_top, Module.finrank_fin_fun]

/-- Helper (Cayley–Hamilton): every power of `A` is a combination of `A^0, …, A^{n-1}`. -/
lemma pow_eq_sum_range (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    ∃ c : ℕ → ℝ, A ^ k = ∑ i ∈ Finset.range n, c i • A ^ i := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, Subsingleton.elim _ _⟩
  refine ⟨(Polynomial.X ^ k %ₘ A.charpoly).coeff, ?_⟩
  rw [Matrix.pow_eq_aeval_mod_charpoly, Polynomial.aeval_eq_sum_range']
  have hne : A.charpoly ≠ 1 := by
    intro h
    have := A.charpoly_natDegree_eq_dim
    rw [h, Polynomial.natDegree_one, Fintype.card_fin] at this
    omega
  calc _ < A.charpoly.natDegree :=
        Polynomial.natDegree_modByMonic_lt _ A.charpoly_monic hne
    _ = n := by simp

/-- Helper (no book label): a matrix with `n` rows over a field has rank `n` iff its
left kernel is trivial. -/
lemma rank_eq_iff_vecMul {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    (M : Matrix (Fin n) ι K) : M.rank = n ↔ ∀ η : Fin n → K, η ᵥ* M = 0 → η = 0 := by
  rw [← rank_transpose, Matrix.rank]
  have hrn := LinearMap.finrank_range_add_finrank_ker (Mᵀ.mulVecLin)
  rw [Module.finrank_fin_fun] at hrn
  constructor
  · intro h η hη
    have hk : Module.finrank K (LinearMap.ker Mᵀ.mulVecLin) = 0 := by omega
    rw [Submodule.finrank_eq_zero] at hk
    have hmem : η ∈ LinearMap.ker Mᵀ.mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_transpose]; exact hη
    rw [hk] at hmem
    simpa using hmem
  · intro h
    have : LinearMap.ker Mᵀ.mulVecLin = ⊥ := LinearMap.ker_eq_bot'.mpr fun η hη =>
      h η (by rwa [mulVecLin_apply, mulVec_transpose] at hη)
    rw [this, finrank_bot] at hrn
    omega

/-- Helper (no book label): two real matrices with `n` rows have the same column space if
their transposes have the same kernel (via `ℛ(M) = 𝒩(Mᵀ)ᗮ` in Euclidean space). -/
lemma range_mulVecLin_eq_of_ker {ι κ : Type} [Fintype ι] [Fintype κ]
    (M : Matrix (Fin n) ι ℝ) (N : Matrix (Fin n) κ ℝ)
    (h : ∀ x, Mᵀ *ᵥ x = 0 ↔ Nᵀ *ᵥ x = 0) :
    LinearMap.range M.mulVecLin = LinearMap.range N.mulVecLin := by
  classical
  have key : ∀ {ι' : Type} [Fintype ι'] [DecidableEq ι'] (P : Matrix (Fin n) ι' ℝ),
      LinearMap.range (toEuclideanLin P) = (LinearMap.ker (toEuclideanLin Pᴴ))ᗮ := by
    intro ι' _ _ P
    rw [toEuclideanLin_conjTranspose_eq_adjoint, ← LinearMap.orthogonal_range,
      Submodule.orthogonal_orthogonal]
  have hk : LinearMap.ker (toEuclideanLin Mᴴ) = LinearMap.ker (toEuclideanLin Nᴴ) := by
    ext x
    simp only [LinearMap.mem_ker, toLpLin_apply, conjTranspose_eq_transpose_of_trivial,
      WithLp.toLp_eq_zero]
    exact h _
  have hr : LinearMap.range (toEuclideanLin M) = LinearMap.range (toEuclideanLin N) := by
    rw [key, key, hk]
  have transfer : ∀ {ι' : Type} [Fintype ι'] [DecidableEq ι'] (P : Matrix (Fin n) ι' ℝ) y,
      y ∈ LinearMap.range P.mulVecLin ↔ WithLp.toLp 2 y ∈ LinearMap.range (toEuclideanLin P) := by
    intro ι' _ _ P y
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨WithLp.toLp 2 v, rfl⟩
    · rintro ⟨v, hv⟩
      refine ⟨WithLp.ofLp v, ?_⟩
      have := congrArg WithLp.ofLp hv
      simpa [toLpLin_apply] using this
  ext y
  rw [transfer, hr, ← transfer]

/-- Helper: `rank M = n` for a matrix with `n` rows iff its range is everything. -/
lemma rank_eq_iff_range_eq_top {ι : Type} [Fintype ι] (M : Matrix (Fin n) ι ℝ) :
    M.rank = n ↔ LinearMap.range M.mulVecLin = ⊤ := by
  rw [rank_eq_iff_surj, LinearMap.range_eq_top]
  rfl

/-- Helper: the reversal `i ↦ n - 1 - i` of `Fin n` has sign `(-1)^{n(n-1)/2}`. -/
lemma sign_revPerm (n : ℕ) :
    Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) = (-1) ^ (n * (n - 1) / 2) := by
  rw [Equiv.Perm.sign_eq_prod_prod_Iio]
  have h : ∀ j : Fin n, ∏ i ∈ Finset.Iio j,
      (if Fin.revPerm i < Fin.revPerm j then (1 : ℤˣ) else -1) = (-1) ^ (j : ℕ) := by
    intro j
    rw [Finset.prod_congr rfl fun i hi => ite_eq_right (by
      rw [Fin.revPerm_apply, Fin.revPerm_apply, Fin.rev_lt_rev]
      exact not_lt.mpr (Finset.mem_Iio.mp hi).le), Finset.prod_const, Fin.card_Iio]
  rw [Finset.prod_congr rfl fun j _ => h j, Finset.prod_pow_eq_pow_sum,
    Fin.sum_univ_eq_sum_range (fun j => j) n, Finset.sum_range_id]

/-- Helper: a positive semidefinite real matrix has a positive semidefinite square root
(built from the spectral theorem). -/
lemma exists_psd_sqrt {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.PosSemidef) :
    ∃ S : Matrix (Fin n) (Fin n) ℝ, S.PosSemidef ∧ S * S = W := by
  set U : Matrix (Fin n) (Fin n) ℝ := (hW.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hspec := hW.1.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  set D : Matrix (Fin n) (Fin n) ℝ := diagonal fun i => Real.sqrt (hW.1.eigenvalues i)
  have hUU : star U * U = 1 := by simp [U]
  refine ⟨U * D * star U, ?_, ?_⟩
  · have := (PosSemidef.diagonal (d := fun i => Real.sqrt (hW.1.eigenvalues i))
      fun i => Real.sqrt_nonneg _).mul_mul_conjTranspose_same U
    simpa [star_eq_conjTranspose] using this
  · have hDD : D * D = diagonal (RCLike.ofReal ∘ hW.1.eigenvalues) := by
      simp only [D, diagonal_mul_diagonal]
      congr 1; ext i
      simp [Real.mul_self_sqrt (hW.eigenvalues_nonneg i)]
    calc U * D * star U * (U * D * star U) = U * D * (star U * U) * D * star U := by
          simp only [Matrix.mul_assoc]
      _ = W := by rw [hUU, Matrix.mul_one, Matrix.mul_assoc U D D, hDD, ← hspec]

/-- Helper: for a symmetric invertible `S`, `(Sv)ᵀ (S S)⁻¹ (Sv) = vᵀv`. -/
lemma dotProduct_sq_inv_mulVec {S : Matrix (Fin n) (Fin n) ℝ} (hS : Sᵀ = S) (hu : IsUnit S.det)
    (v : Fin n → ℝ) : (S *ᵥ v) ⬝ᵥ ((S * S)⁻¹ *ᵥ (S *ᵥ v)) = v ⬝ᵥ v := by
  have h1 : S⁻¹ *ᵥ (S *ᵥ v) = v := by rw [mulVec_mulVec, nonsing_inv_mul S hu, one_mulVec]
  rw [Matrix.mul_inv_rev, ← mulVec_mulVec, h1, dotProduct_comm, dotProduct_mulVec,
    ← mulVec_transpose, hS, mulVec_mulVec, mul_nonsing_inv S hu, one_mulVec]

end S0

/-! ## From `Foundations/Integrals.lean` -/

section S1

open Matrix MeasureTheory intervalIntegral Filter Topology ProbabilityTheory
open scoped Matrix
variable {n m p : ℕ}
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `Admissible T u`: the input `u` is square-integrable on `(0, T]` (`MemLp u 2` for Lebesgue
measure restricted to `(0, T]`). These are the inputs allowed in `ControllableOn`. For `T ≤ 0`
the interval is empty and every input is admissible.

DECISION: the book's input space `𝒰_T` consists of piecewise continuous signals. Mathlib has no
piecewise continuity on an interval, so square-integrable signals are used instead: they contain
the piecewise continuous ones, they form the Hilbert space in which the book's adjoint argument
lives, and the minimum-energy input is continuous.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 13.2. -/
@[blueprint "def:admissible"
  (title := "Admissible inputs")
  (statement := /-- Let $T \in \mathbb{R}$. An input $u : \mathbb{R} \to \mathbb{R}^m$ (the
    coordinates indexed by a finite set) is \emph{admissible on $[0, T]$} if it is
    square-integrable on $(0, T]$:
    \[
    \int_{(0, T]} \lVert u(t)\rVert^2\,dt < \infty
    \]
    ($u$ measurable for Lebesgue measure on $(0, T]$). For $T \le 0$ every input is
    admissible. The book takes the piecewise continuous inputs instead; they are admissible.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~13.2.
  -/)]
def Admissible (T : ℝ) (u : ℝ → ι → ℝ) : Prop :=
  MemLp u 2 (volume.restrict (Set.Ioc 0 T))

/-- `energy T u = ∫₀ᵀ u(t)ᵀu(t) dt`, the energy `‖u‖²` of the input in the book's input space
`𝒰_T`. It is written with the dot product, the squared Euclidean norm of `u(t)`, and not with
Mathlib's default sup norm on `ι → ℝ`. The integral is oriented (`∫₀ᵀ = -∫ᵀ₀` for `T < 0`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 13.2 and Theorem 13.3. -/
@[blueprint "def:energy"
  (title := "Energy of an input")
  (statement := /-- Let $T \in \mathbb{R}$ and $u : \mathbb{R} \to \mathbb{R}^m$ (the
    coordinates indexed by a finite set). The \emph{energy} of $u$ on $[0, T]$ is
    \[
    \int_0^T u(t)^{\mathsf{T}} u(t)\,dt = \int_0^T \lVert u(t)\rVert_2^2\,dt ,
    \]
    the integral being oriented ($\int_0^T = -\int_T^0$ for $T < 0$).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~13.2 and Theorem~13.3.
  -/)]
noncomputable def energy (T : ℝ) (u : ℝ → ι → ℝ) : ℝ :=
  ∫ t in (0)..T, u t ⬝ᵥ u t

/-- Helper: continuous inputs are admissible. -/
lemma admissible_of_continuous {u : ℝ → Fin m → ℝ} (hu : Continuous u) (T : ℝ) :
    Admissible T u := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hu.continuousOn
  have htop : MemLp u ⊤ (volume.restrict (Set.Ioc 0 T)) :=
    memLp_top_of_bound (hu.aestronglyMeasurable (μ := volume.restrict (Set.Ioc 0 T))) C
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => hC t (Set.Ioc_subset_Icc_self ht))
  exact htop.mono_exponent le_top

/-- Helper: continuous · integrable is integrable on `(0,T]`. -/
lemma integrableOn_dotProduct {l : ℕ} {T : ℝ} {g v : ℝ → Fin l → ℝ} (hg : Continuous g)
    (hv : IntegrableOn v (Set.Ioc 0 T)) :
    IntegrableOn (fun τ => g τ ⬝ᵥ v τ) (Set.Ioc 0 T) := by
  simp only [dotProduct]
  refine integrable_finsetSum _ fun j _ => ?_
  exact IntegrableOn.continuousOn_mul_of_subset ((continuous_apply j).comp hg).continuousOn
    (hv.eval j) isCompact_Icc measurableSet_Ioc Set.Ioc_subset_Icc_self

/-- Helper: continuous matrix times integrable vector is integrable on `(0,T]`. -/
lemma integrableOn_mulVec {k l : ℕ} {T : ℝ} {M : ℝ → Matrix (Fin k) (Fin l) ℝ}
    (hM : Continuous M) {u : ℝ → Fin l → ℝ} (hu : IntegrableOn u (Set.Ioc 0 T)) :
    IntegrableOn (fun τ => M τ *ᵥ u τ) (Set.Ioc 0 T) := by
  refine Integrable.of_eval fun i => ?_
  exact integrableOn_dotProduct (g := fun τ => fun j => M τ i j)
    (continuous_pi fun j => hM.matrix_elem i j) hu

/-- Helper: admissible (`L²`) inputs are integrable on `(0,T]`. -/
lemma admissible_integrableOn {T : ℝ} {u : ℝ → Fin m → ℝ} (hu : Admissible T u) :
    IntegrableOn u (Set.Ioc 0 T) :=
  hu.integrable one_le_two

/-- Helper (tendsto_zero_of_bound). -/
lemma tendsto_zero_of_bound {f : ℝ → ℝ} {K β : ℝ} (hβ : 0 < β)
    (h : ∀ t, 0 ≤ t → |f t| ≤ K * Real.exp (-β * t)) : Filter.Tendsto f Filter.atTop (nhds 0) := by
  have hlin : Filter.Tendsto (fun t => -β * t) Filter.atTop Filter.atBot :=
    Filter.tendsto_id.const_mul_atTop_of_neg (by linarith)
  have hg : Filter.Tendsto (fun t => K * Real.exp (-β * t)) Filter.atTop (nhds 0) := by
    simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul K
  exact squeeze_zero_norm' ((Filter.eventually_ge_atTop 0).mono fun t ht => by
    rw [Real.norm_eq_abs]; exact h t ht) hg

/-- Helper (integrableOn_Ioi_of_bound). -/
lemma integrableOn_Ioi_of_bound {f : ℝ → ℝ} (hf : Continuous f) {K β : ℝ} (hβ : 0 < β)
    (h : ∀ t, 0 ≤ t → |f t| ≤ K * Real.exp (-β * t)) : IntegrableOn f (Set.Ioi 0) := by
  refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 hβ).const_mul K)
    hf.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
  rw [Real.norm_eq_abs]
  exact h t (le_of_lt ht)

/-- Helper (continuous_conj). -/
lemma continuous_conj (A Y : Matrix (Fin n) (Fin n) ℝ) :
    Continuous fun t => NormedSpace.exp ((t : ℝ) • A) * Y * (NormedSpace.exp ((t : ℝ) • A))ᵀ :=
  ((continuous_expm A).matrix_mul continuous_const).matrix_mul (continuous_expm A).matrix_transpose

/-- Helper (integrableOn_conj). -/
lemma integrableOn_conj (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsHurwitz A)
    (Y : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    IntegrableOn (fun t => (NormedSpace.exp ((t : ℝ) • A) * Y * (NormedSpace.exp ((t : ℝ) • A))ᵀ) i
        j) (Set.Ioi 0) := by
  obtain ⟨K, β, hβ, h⟩ := conj_decay A hA Y
  exact integrableOn_Ioi_of_bound ((continuous_conj A Y).matrix_elem i j) hβ fun t ht => h t ht i j

/-- Helper (tendsto_conj). -/
lemma tendsto_conj (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsHurwitz A)
    (Y : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    Filter.Tendsto (fun t => (NormedSpace.exp ((t : ℝ) • A) * Y * (NormedSpace.exp ((t : ℝ) • A))ᵀ)
        i j) Filter.atTop (nhds 0) := by
  obtain ⟨K, β, hβ, h⟩ := conj_decay A hA Y
  exact tendsto_zero_of_bound hβ fun t ht => h t ht i j

/-- Helper: an entrywise integral of a continuous matrix function, times a vector, is the
integral of the product. -/
lemma matrix_intervalIntegral_mulVec {k l : ℕ} (M : ℝ → Matrix (Fin k) (Fin l) ℝ)
    (hM : Continuous M) (a b : ℝ) (w : Fin l → ℝ) :
    (Matrix.of fun i j => ∫ τ in a..b, M τ i j) *ᵥ w = ∫ τ in a..b, M τ *ᵥ w := by
  have hg : Continuous fun t => M t *ᵥ w := hM.matrix_mulVec continuous_const
  ext i
  have := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) i).intervalIntegral_comp_comm
    (hg.intervalIntegrable (μ := volume) a b)
  simp only [ContinuousLinearMap.proj_apply] at this
  rw [← this]
  simp only [mulVec, dotProduct, of_apply]
  rw [intervalIntegral.integral_finsetSum]
  · simp only [intervalIntegral.integral_mul_const]
  · exact fun j _ => ((hM.matrix_elem i j).intervalIntegrable a b).mul_const _

/-- Helper: entrywise integrals commute with fixed left and right matrix factors. -/
lemma intervalIntegral_conj {k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (Y : Matrix (Fin k) (Fin n) ℝ)
    (M : ℝ → Matrix (Fin k) (Fin k) ℝ) (hM : Continuous M) (a b : ℝ) :
    (Matrix.of fun i j => ∫ t in a..b, (X * M t * Y) i j) =
      X * (Matrix.of fun i j => ∫ t in a..b, M t i j) * Y := by
  have hMi : ∀ k l, IntervalIntegrable (fun t => M t k l) volume a b :=
    fun k l => (hM.matrix_elem k l).intervalIntegrable a b
  ext i j
  simp only [of_apply, Matrix.mul_apply]
  rw [intervalIntegral.integral_finsetSum fun l _ =>
    (IntervalIntegrable.sum Finset.univ fun c _ => ((hMi c l).const_mul (X i c))).congr
      (fun t _ => by simp [Finset.sum_apply]) |>.mul_const (Y l j)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_finsetSum fun c _ =>
    (hMi c l).const_mul (X i c)]
  simp only [intervalIntegral.integral_const_mul]

/-- Helper: the dot product of two admissible (`L²`) signals is integrable on `(0, T]`. -/
lemma admissible_dot_integrable {T : ℝ} {u v : ℝ → Fin m → ℝ} (hu : Admissible T u)
    (hv : Admissible T v) : IntegrableOn (fun t => u t ⬝ᵥ v t) (Set.Ioc 0 T) := by
  simp only [dotProduct]
  exact integrable_finsetSum _ fun j _ => (hu.eval j).integrable_mul (hv.eval j) (p := 2) (q := 2)

/-- Helper (no book label, l13:thm:ltv, l14:thm:ltv): a dot product with a fixed vector commutes
with interval integration. -/
theorem dotProduct_intervalIntegral {k : ℕ} (v : Fin k → ℝ) {f : ℝ → Fin k → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    v ⬝ᵥ (∫ τ in a..b, f τ) = ∫ τ in a..b, v ⬝ᵥ f τ := by
  have := (LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ v)).intervalIntegral_comp_comm hf
  simpa using this.symm

open Set in
/-- Helper (no book label, l13:thm:ltv, l14:thm:ltv): a continuous real function of a piecewise
continuous function on `[a, b]` is interval integrable on `[a, b]`. -/
theorem IsPiecewiseContinuousOn.intervalIntegrable_comp {E : Type*} [TopologicalSpace E]
    {f : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hf : IsPiecewiseContinuousOn (Icc a b) f)
    {g : E → ℝ} (hg : Continuous g) : IntervalIntegrable (fun t => g (f t)) volume a b :=
  (hf.comp hg).intervalIntegrable (by rw [uIcc_of_le hab])

open Set in
/-- Helper (no book label, l13:thm:ltv, l14:thm:ltv): a continuous `ℝ^k`-valued function of a
piecewise continuous function on `[a, b]` is interval integrable on `[a, b]`. -/
theorem IsPiecewiseContinuousOn.intervalIntegrable_vec {E : Type*} [TopologicalSpace E] {k : ℕ}
    {f : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hf : IsPiecewiseContinuousOn (Icc a b) f)
    {g : E → Fin k → ℝ} (hg : Continuous g) : IntervalIntegrable (fun t => g (f t)) volume a b :=
  have h := fun i => hf.intervalIntegrable_comp hab ((continuous_apply i).comp hg)
  ⟨Integrable.of_eval fun i => (h i).1, Integrable.of_eval fun i => (h i).2⟩

open Set in
/-- Helper (no book label, l13:thm:ltv, l14:thm:ltv): a function vanishing on `[a, b]` except at
finitely many points has zero integral over `[a, b]`. -/
theorem intervalIntegral_eq_zero_of_eq_zero_off_finset {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (S : Finset ℝ) (hf : ∀ t ∈ Icc a b, t ∉ S → f t = 0) : ∫ t in a..b, f t = 0 := by
  have hS : ∀ᵐ t ∂volume, t ∉ (S : Set ℝ) :=
    (measure_eq_zero_iff_ae_notMem).1 (S.finite_toSet.measure_zero _)
  rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ)) ?_, intervalIntegral.integral_zero]
  filter_upwards [hS] with t ht htab
  rw [uIoc_of_le hab] at htab
  exact hf t (Ioc_subset_Icc_self htab) ht

open Set in
/-- Helper (no book label, l13:thm:ltv, l14:thm:ltv): a nonnegative piecewise continuous function
on `[a, b]`, `a < b`, with zero integral vanishes on `[a, b]` except at finitely many points. -/
theorem IsPiecewiseContinuousOn.eq_zero_of_integral_eq_zero {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg : IsPiecewiseContinuousOn (Icc a b) g) (h0 : ∀ t ∈ Icc a b, 0 ≤ g t)
    (hint : ∫ t in a..b, g t = 0) : ∃ S : Finset ℝ, ∀ t ∈ Icc a b, t ∉ S → g t = 0 := by
  obtain ⟨S, hc, -⟩ := hg a b
  refine ⟨S, fun t ht htS => ?_⟩
  have hct : ContinuousWithinAt g (Icc a b) t := hc t ⟨ht, ht⟩ htS
  by_contra hne
  have hpos : 0 < g t := lt_of_le_of_ne (h0 t ht) (Ne.symm hne)
  have hae := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hab.le
    ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs =>
      h0 s (Ioc_subset_Icc_self hs)))
    (hg.intervalIntegrable_comp hab.le continuous_id)).1 hint
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc] at hae
  have hU : {s | g t / 2 < g s} ∈ 𝓝[Icc a b] t :=
    hct (Ioi_mem_nhds (half_lt_self hpos))
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhdsWithin_iff.1 hU
  set l := max a (t - ε)
  set r := min b (t + ε)
  have hlr : l < r := by
    simp only [l, r, max_lt_iff, lt_min_iff]
    have := ht.1; have := ht.2
    refine ⟨⟨hab, ?_⟩, ?_, ?_⟩ <;> linarith
  have hJ : ∀ᵐ s ∂volume, s ∉ Ioo l r := by
    filter_upwards [hae] with s hs hsJ
    have hsab : s ∈ Ioc a b := ⟨lt_of_le_of_lt (le_max_left _ _) hsJ.1,
      (hsJ.2.trans_le (min_le_left _ _)).le⟩
    have hball : s ∈ Metric.ball t ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor
      · linarith [lt_of_le_of_lt (le_max_right a (t - ε)) hsJ.1]
      · linarith [lt_of_lt_of_le hsJ.2 (min_le_right b (t + ε))]
    have := hεU ⟨hball, Ioc_subset_Icc_self hsab⟩
    simp only [mem_ofPred_eq] at this
    have h0' := hs hsab
    simp only [Pi.zero_apply] at h0'
    linarith
  have := (measure_eq_zero_iff_ae_notMem).2 hJ
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at this
  linarith

/-- Helper (no book label, l13:thm:ltv, l14:thm:ltv): `vᵀv ≥ 0`. -/
theorem dotProduct_self_nonneg' {k : ℕ} (v : Fin k → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

end S1

/-! ## From `Foundations/JordanForm.lean` -/

section S2

open Matrix MeasureTheory intervalIntegral Filter Topology ProbabilityTheory
open scoped Matrix
variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- For a matrix `J` in Jordan form (`IsJordanForm`) and `μ ∈ ℂ`, the indices of the last rows
of the Jordan blocks of `J` for the eigenvalue `μ`: the `i` with `J i i = μ` whose superdiagonal
entry `J i (i+1)` (if there is one) is `0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 13.9. -/
@[blueprint "def:jordanLastRows"
  (title := "Last rows of the Jordan blocks for an eigenvalue")
  (statement := /-- Let $J \in \mathbb{C}^{n\times n}$ and $\mu \in \mathbb{C}$. The set of
    \emph{last rows of the Jordan blocks of $J$ for $\mu$} is
    \[
    \{\, i \in \{1, \dots, n\} : J_{ii} = \mu \text{ and } J_{i,i+1} = 0 \text{ if } i < n \,\} .
    \]
    When $J$ is in Jordan form (\cref{def:isJordanForm}), these are exactly the indices of the
    last rows of the Jordan blocks of $J$ with eigenvalue $\mu$, one per block.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~13.9.
  -/)]
noncomputable def jordanLastRows (J : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i => J i i = μ ∧ ∀ j : Fin n, (j : ℕ) = (i : ℕ) + 1 → J i j = 0

/-- Dictionary entry `genEigenspace` (book l04:def:geneig; module `Foundations/JordanForm`): the
generalized eigenspace `G_μ = 𝒩((A - μI)ⁿ)`. -/
def genEigenspace {K : Type*} [Field K] (A : Matrix (Fin n) (Fin n) K) (μ : K) :
    Submodule K (Fin n → K) :=
  LinearMap.ker ((A - μ • (1 : Matrix (Fin n) (Fin n) K)) ^ n).mulVecLin

/-- Dictionary entry `jordanIdx` (book l04:thm:jordan; module `Foundations/JordanForm`): blocks
`b = 0, …, q-1` of sizes `k b` laid out consecutively in `Fin n` (`∑ k b = n`); the position of
the `j`-th row/column of block `b`. -/
def jordanIdx {q : ℕ} (k : Fin q → ℕ) (h : ∑ b, k b = n) (b : Fin q) (j : Fin (k b)) : Fin n :=
  finCongr h (finSigmaFinEquiv ⟨b, j⟩)

/-- `l04:lem:chain` A Jordan chain `x₁, …, x_k` is linearly independent, its span is
`A`-invariant, and `A[x₁ ⋯ x_k] = [x₁ ⋯ x_k] J_k(λ)`.
DECISION: "the representation of `A|_{span}` in the basis `x₁, …, x_k` is `J_k(λ)`" is the matrix
identity the book gives after "that is". -/
theorem jordan_chain (A : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) {k : ℕ} (x : Fin k → Fin n → ℂ)
    (hx : IsJordanChain A μ x) :
    LinearIndependent ℂ x ∧ IsInvariant A.mulVecLin (Submodule.span ℂ (Set.range x)) ∧
    A * Matrix.of (fun r j => x j r) = Matrix.of (fun r j => x j r) * jordanBlock k μ := by
  obtain ⟨-, h0, hs⟩ := hx
  have key : ∀ v : Fin n → ℂ,
      A *ᵥ v = μ • v + (A - μ • (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ v := fun v => by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    abel
  refine ⟨linearIndependent_of_chain (A - μ • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVecLin x
    (fun i hi => h0 i hi) (fun i j hij => hs i j hij), ?_, ?_⟩
  · have hgen : ∀ j, A *ᵥ x j ∈ Submodule.span ℂ (Set.range x) := by
      intro j
      have hN : (A - μ • (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ x j ∈
          Submodule.span ℂ (Set.range x) := by
        by_cases hj : (j : ℕ) = 0
        · rw [(h0 j hj).2]
          exact zero_mem _
        · rw [hs ⟨j - 1, by omega⟩ j (by change (j : ℕ) = j - 1 + 1; omega)]
          exact Submodule.subset_span ⟨_, rfl⟩
      rw [key]
      exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)) hN
    have hle : Submodule.span ℂ (Set.range x) ≤
        (Submodule.span ℂ (Set.range x)).comap A.mulVecLin :=
      Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hgen j)
    exact fun y hy => hle hy
  · ext r j
    have hsplit : ∀ l : Fin k, x l r * jordanBlock k μ l j =
        (if l = j then x l r * μ else 0) + (if (j : ℕ) = (l : ℕ) + 1 then x l r else 0) := by
      intro l
      simp only [jordanBlock, Matrix.of_apply]
      by_cases h1 : l = j
      · subst h1
        simp
      · by_cases h2 : (j : ℕ) = l + 1 <;> simp [h1, h2]
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.of_apply, hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    change (A *ᵥ x j) r = _
    rw [key]
    by_cases hj : (j : ℕ) = 0
    · rw [(h0 j hj).2, Finset.sum_eq_zero (fun l _ => ite_eq_right (by omega))]
      simp [mul_comm]
    · rw [hs ⟨j - 1, by omega⟩ j (by change (j : ℕ) = j - 1 + 1; omega),
        Finset.sum_eq_single ⟨j - 1, by omega⟩
          (fun l _ hl => ite_eq_right (fun h => hl (Fin.ext (by simp; omega)))) (by simp),
        ite_eq_left (by change (j : ℕ) = j - 1 + 1; omega)]
      simp [mul_comm]

/-- Helper (no book label, l04:thm:gendecomp): `G_μ = 𝒩((A - μI)ⁿ)` is Mathlib's maximal generalized
eigenspace of `A` (as the linear map `Matrix.toLinAlgEquiv' A`). -/
theorem genEigenspace_eq_maxGenEigenspace {K : Type*} [Field K] (A : Matrix (Fin n) (Fin n) K) (μ :
    K) :
    genEigenspace A μ = Module.End.maxGenEigenspace (Matrix.toLinAlgEquiv' A) μ := by
  rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank, Module.finrank_fin_fun,
    Module.End.genEigenspace_nat, genEigenspace, mulVecLin_eq_toLinAlgEquiv', map_pow, map_sub,
        map_smul,
    map_one]

/-- `l04:thm:gendecomp` Let `λ₁, …, λ_s` be the distinct eigenvalues of `A`, `Gᵢ = G_{λᵢ}`.
(i) `Gᵢ` is `A`-invariant and `(A - λᵢI)ⁿ = 0` on `Gᵢ`; (ii) the only eigenvalue of `A|_{Gᵢ}` is
`λᵢ`; (iii) `dim Gᵢ = mᵢ`; (iv) every `x ∈ ℂⁿ` is uniquely `x₁ + ⋯ + x_s` with `xᵢ ∈ Gᵢ`.
DECISION: "the only eigenvalue of `A|_{Gᵢ}` is `λᵢ`" is: `λᵢ` has an eigenvector in `Gᵢ`, and
every eigenvector in `Gᵢ` has eigenvalue `λᵢ`. -/
theorem gen_eigenspace_decomposition (A : Matrix (Fin n) (Fin n) ℂ) {s : ℕ} (lam : Fin s → ℂ)
    (hlam : Function.Injective lam) (hσ : Set.range lam = spectrum ℂ A) :
    (∀ i, IsInvariant A.mulVecLin (genEigenspace A (lam i)) ∧
      ∀ x ∈ genEigenspace A (lam i), (A - lam i • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ n *ᵥ x = 0) ∧
    (∀ i, (∃ x ∈ genEigenspace A (lam i), x ≠ 0 ∧ A *ᵥ x = lam i • x) ∧
      ∀ (μ : ℂ) (x : Fin n → ℂ), x ∈ genEigenspace A (lam i) → x ≠ 0 → A *ᵥ x = μ • x →
        μ = lam i) ∧
    (∀ i, Module.finrank ℂ (genEigenspace A (lam i)) = algMult A (lam i)) ∧
    ∀ x : Fin n → ℂ, ∃! y : Fin s → Fin n → ℂ,
      (∀ i, y i ∈ genEigenspace A (lam i)) ∧ ∑ i, y i = x := by
  set f : Module.End ℂ (Fin n → ℂ) := Matrix.toLinAlgEquiv' A with hf
  have hfx : ∀ v, f v = A *ᵥ v := fun v => Matrix.toLinAlgEquiv'_apply A v
  have hspec : ∀ μ, μ ∈ spectrum ℂ A ↔ f.HasEigenvalue μ := fun μ => by
    rw [Module.End.hasEigenvalue_iff_mem_spectrum, hf, AlgEquiv.spectrum_eq]
  refine ⟨fun i => ⟨fun x hx => ?_, fun x hx => hx⟩, fun i => ⟨?_, fun μ x hx hx0 hAx => ?_⟩,
    fun i => ?_, fun x => ?_⟩
  · -- invariance
    have hc : Commute ((A - lam i • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ n) A :=
      ((Commute.refl A).sub_left ((Commute.one_left A).smul_left (lam i))).pow_left n
    change ((A - lam i • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ n) *ᵥ (A *ᵥ x) = 0
    rw [Matrix.mulVec_mulVec, hc.eq, ← Matrix.mulVec_mulVec]
    change A *ᵥ (((A - lam i • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ n).mulVecLin x) = 0
    rw [hx, Matrix.mulVec_zero]
  · obtain ⟨x, hx⟩ := ((hspec _).mp (hσ ▸ Set.mem_range_self i)).exists_hasEigenvector
    refine ⟨x, ?_, hx.2, ?_⟩
    · rw [genEigenspace_eq_maxGenEigenspace, ← hf]
      exact Module.End.eigenspace_le_maxGenEigenspace hx.1
    · rw [← hfx]
      exact Module.End.mem_eigenspace_iff.mp hx.1
  · have h1 : ((A - lam i • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ n) *ᵥ x = 0 := hx
    rw [sub_smul_one_pow_mulVec_of_mulVec_eq_smul A (lam i) μ x hAx, smul_eq_zero] at h1
    rcases h1 with h1 | h1
    · exact sub_eq_zero.mp (pow_eq_zero_iff'.mp h1).1
    · exact absurd h1 hx0
  · rw [genEigenspace_eq_maxGenEigenspace, ← hf, LinearMap.finrank_maxGenEigenspace_eq, algMult, hf,
      ← Matrix.charpoly_toLin']
    rfl
  · have hG : ∀ i, genEigenspace A (lam i) = f.maxGenEigenspace (lam i) := fun i => by
      rw [genEigenspace_eq_maxGenEigenspace, hf]
    have hind : iSupIndep fun i => genEigenspace A (lam i) := by
      simp only [hG]
      exact f.independent_maxGenEigenspace.comp hlam
    have htop : ⨆ i, genEigenspace A (lam i) = ⊤ := by
      rw [eq_top_iff, ← Module.End.iSup_maxGenEigenspace_eq_top f]
      refine iSup_le fun μ => ?_
      by_cases hμ : μ ∈ spectrum ℂ A
      · rw [← hσ] at hμ
        obtain ⟨i, rfl⟩ := hμ
        rw [← hG]
        exact le_iSup (fun i => genEigenspace A (lam i)) i
      · have h0 : f.maxGenEigenspace μ = ⊥ := by
          by_contra h
          rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank, Module.finrank_fin_fun] at h
          exact hμ ((hspec μ).mpr (Module.End.hasEigenvalue_of_hasGenEigenvalue (k := n) h))
        rw [h0]
        exact bot_le
    have hx : x ∈ ⨆ i ∈ (Finset.univ : Finset (Fin s)), genEigenspace A (lam i) := by
      simp [htop]
    obtain ⟨y, hy⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ x).mp hx
    refine ⟨fun i => (y i : Fin n → ℂ), ⟨fun i => (y i).2, hy⟩, fun y' hy' => ?_⟩
    funext i
    exact (iSupIndep_iff_finsetSum_eq_imp_eq _).mp hind Finset.univ y' (fun i => (y i : Fin n → ℂ))
      (fun i _ => ⟨hy'.1 i, (y i).2⟩) (by rw [hy'.2, hy]) i (Finset.mem_univ i)

/-- Helper (no book label, l04:thm:jordan): Jordan chains `X b` of lengths `k b` (eigenvalues
`μ b`) whose vectors span `ℂⁿ` (`∑ k b = n`) are the columns of an invertible `M` with
`M⁻¹AM = jordanMatrix μ k (finSigmaFinEquiv.trans (finCongr (h`.))) -/
theorem exists_jordanMatrix_conj_of_chains (A : Matrix (Fin n) (Fin n) ℂ) {q : ℕ} (μ : Fin q → ℂ)
    (k : Fin q → ℕ) (h : ∑ b, k b = n) (X : Fin q → ℕ → Fin n → ℂ)
    (hX : ∀ b, IsJordanChain A (μ b) (fun j : Fin (k b) => X b j))
    (hspan : ⊤ ≤ Submodule.span ℂ (Set.range fun y : (Σ b, Fin (k b)) => X y.1 y.2)) :
    ∃ M : Matrix (Fin n) (Fin n) ℂ, IsUnit M.det ∧
      (∀ b, IsJordanChain A (μ b) (fun j r => M r (jordanIdx k h b j))) ∧
      M⁻¹ * A * M = jordanMatrix μ k (finSigmaFinEquiv.trans (finCongr h)) ∧ A = M * jordanMatrix μ
          k (finSigmaFinEquiv.trans (finCongr h)) * M⁻¹ := by
  let e : (Σ b, Fin (k b)) ≃ Fin n := finSigmaFinEquiv.trans (finCongr h)
  let M : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun r c => X (e.symm c).1 (e.symm c).2 r
  have hMe : ∀ y r, M r (e y) = X y.1 y.2 r := by
    intro y r
    simp only [M, of_apply]
    rw [Equiv.symm_apply_apply]
  have hli : LinearIndependent ℂ M.col := by
    apply linearIndependent_of_top_le_span_of_card_eq_finrank
    · have : M.col = (fun y : (Σ b, Fin (k b)) => X y.1 y.2) ∘ e.symm := rfl
      rw [this, EquivLike.range_comp]
      exact hspan
    · simp
  have hdet : IsUnit M.det :=
    (Matrix.isUnit_iff_isUnit_det M).1 (linearIndependent_col_iff_isUnit.1 hli)
  have hAM : A * M = M * jordanMatrix μ k (finSigmaFinEquiv.trans (finCongr h)) := by
    ext r c
    obtain ⟨⟨b, j⟩, rfl⟩ := e.surjective c
    have hc := congrFun (congrFun (jordan_chain A (μ b) _ (hX b)).2.2 r) j
    simp only [Matrix.mul_apply, of_apply] at hc
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [hMe]
    rw [hc, ← e.sum_comp]
    simp only [hMe]
    rw [Fintype.sum_sigma, Finset.sum_eq_single b]
    · refine Finset.sum_congr rfl fun j' _ => ?_
      simp [jordanMatrix, e, blockDiagonal'_apply]
    · intro b' _ hb'
      refine Finset.sum_eq_zero fun j' _ => ?_
      simp [jordanMatrix, e, blockDiagonal'_apply, hb']
    · simp
  refine ⟨M, hdet, fun b => ?_, ?_, ?_⟩
  · have : (fun (j : Fin (k b)) r => M r (jordanIdx k h b j)) = fun j : Fin (k b) => X b j := by
      funext j r
      exact hMe ⟨b, j⟩ r
    rw [this]
    exact hX b
  · rw [Matrix.mul_assoc, hAM, ← Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.one_mul]
  · rw [← hAM, Matrix.mul_assoc, mul_nonsing_inv _ hdet, Matrix.mul_one]

/-- `l04:thm:jordan` Let `λ₁, …, λ_s` be the distinct eigenvalues of `A`. There is an invertible
`M` whose columns are Jordan chains of `A` with `A = MJM⁻¹`,
`J = M⁻¹AM = diag(J^{(1)}, …, J^{(s)})`,
`J^{(i)}` collecting the Jordan blocks of `λᵢ`. For each `λᵢ`: (i) the number of blocks is
`rᵢ`; (ii) the block sizes add up to `mᵢ`; (iii) for every `k ≥ 1`, the number of blocks of size
`≥ k` is `rank (A - λᵢI)^{k-1} - rank (A - λᵢI)^k`.
DECISION: the blocks are `b = 0, …, q-1` with sizes `k b ≥ 1` and eigenvalues `lam (ev b)`;
`ev` monotone puts the blocks of `λ₁` first, then those of `λ₂`, … (the grouping `J^{(i)}`);
`J = jordanMatrix`; the columns of `M` at the positions of block `b` (`jordanIdx`) form a Jordan
chain for `lam (ev b)`. (iii) is stated additively (`#blocks + rank Nᵏ = rank N^{k-1}`), avoiding
truncated subtraction. Uniqueness is `jordan_form_unique`. A book theorem; proved here. -/
theorem jordan_form (A : Matrix (Fin n) (Fin n) ℂ) {s : ℕ} (lam : Fin s → ℂ)
    (hlam : Function.Injective lam) (hσ : Set.range lam = spectrum ℂ A) :
    ∃ (q : ℕ) (ev : Fin q → Fin s) (k : Fin q → ℕ) (h : ∑ b, k b = n)
      (M : Matrix (Fin n) (Fin n) ℂ),
      Monotone ev ∧ (∀ b, 0 < k b) ∧ IsUnit M.det ∧
      (∀ b, IsJordanChain A (lam (ev b)) (fun j r => M r (jordanIdx k h b j))) ∧
      M⁻¹ * A * M = jordanMatrix (fun b => lam (ev b)) k (finSigmaFinEquiv.trans (finCongr h)) ∧
      A = M * jordanMatrix (fun b => lam (ev b)) k (finSigmaFinEquiv.trans (finCongr h)) * M⁻¹ ∧
      ∀ i : Fin s,
        (Finset.univ.filter fun b => ev b = i).card = geoMult A (lam i) ∧
        ∑ b ∈ Finset.univ.filter (fun b => ev b = i), k b = algMult A (lam i) ∧
        ∀ j : ℕ, 1 ≤ j →
          (Finset.univ.filter fun b => ev b = i ∧ j ≤ k b).card +
              ((A - lam i • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ j).rank =
            ((A - lam i • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ (j - 1)).rank := by
  classical
  obtain ⟨-, -, hdim, huniq⟩ :=
    gen_eigenspace_decomposition A lam hlam hσ
  -- the nilpotent parts `N i = (A - λᵢI)|_{Gᵢ}`
  have hinv : ∀ i, ∀ y ∈ genEigenspace A (lam i),
      (A - lam i • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVecLin y ∈ genEigenspace A (lam i) := by
    intro i y hy
    simp only [genEigenspace, LinearMap.mem_ker, mulVecLin_apply] at hy ⊢
    rw [mulVec_mulVec, ← pow_succ, pow_succ', ← mulVec_mulVec, hy, mulVec_zero]
  let N : ∀ i, genEigenspace A (lam i) →ₗ[ℂ] genEigenspace A (lam i) := fun i =>
    (A - lam i • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVecLin.restrict (hinv i)
  have hN : ∀ i (y : genEigenspace A (lam i)), ((N i y : genEigenspace A (lam i)) : Fin n → ℂ) =
      (A - lam i • (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ y := fun i y => rfl
  have hNpow : ∀ i (m : ℕ) (y : genEigenspace A (lam i)),
      (((N i ^ m) y : genEigenspace A (lam i)) : Fin n → ℂ) =
        ((A - lam i • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ m) *ᵥ y := by
    intro i m y
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', mul_apply_eq_comp, hN, ih, mulVec_mulVec, ← pow_succ']
  have hnil : ∀ i, N i ^ (n + 1) = 0 := by
    intro i
    ext y
    have hy := y.2
    simp only [genEigenspace, LinearMap.mem_ker, mulVecLin_apply] at hy
    rw [hNpow, pow_succ', ← mulVec_mulVec, hy, mulVec_zero]
    rfl
  have hcb := fun i => nilpotent_chain_basis (N i) (n + 1) (by omega)
    (hnil i)
  choose p w kk hprop hli hsp using hcb
  -- dimension count
  have hfr : ∀ i, Module.finrank ℂ (genEigenspace A (lam i)) = ∑ t, kk i t := by
    intro i
    have := finrank_span_eq_card (hli i)
    rw [hsp i, finrank_top] at this
    rw [this, Fintype.card_sigma]
    simp
  have htot : ∑ i, ∑ t, kk i t = n := by
    let L : (∀ i, genEigenspace A (lam i)) →ₗ[ℂ] (Fin n → ℂ) :=
      ∑ i, (genEigenspace A (lam i)).subtype ∘ₗ LinearMap.proj i
    have hL : ∀ y, L y = ∑ i, ((y i : genEigenspace A (lam i)) : Fin n → ℂ) := by
      intro y
      simp [L]
    have hbij : Function.Bijective L := by
      constructor
      · intro y y' hyy
        rw [hL, hL] at hyy
        obtain ⟨z, -, hz⟩ := huniq (∑ i, ((y i : genEigenspace A (lam i)) : Fin n → ℂ))
        have e1 := hz (fun i => y i) ⟨fun i => (y i).2, rfl⟩
        have e2 := hz (fun i => y' i) ⟨fun i => (y' i).2, hyy.symm⟩
        funext i
        exact Subtype.ext (congrFun (e1.trans e2.symm) i)
      · intro x
        obtain ⟨z, ⟨hz, hsum⟩, -⟩ := huniq x
        exact ⟨fun i => ⟨z i, hz i⟩, by rw [hL]; exact hsum⟩
    have := (LinearEquiv.ofBijective L hbij).finrank_eq
    rw [Module.finrank_pi_fintype, Module.finrank_fin_fun] at this
    simp_rw [hfr] at this
    exact this
  -- the blocks
  let σ : (Σ i, Fin (p i)) ≃ Fin (∑ i, p i) := finSigmaFinEquiv
  let ev : Fin (∑ i, p i) → Fin s := fun b => (σ.symm b).1
  let kb : Fin (∑ i, p i) → ℕ := fun b => kk (σ.symm b).1 (σ.symm b).2
  have h : ∑ b, kb b = n := by
    rw [← htot]
    exact (σ.symm.sum_comp (fun x : (Σ i, Fin (p i)) => kk x.1 x.2)).trans
      (Fintype.sum_sigma _)
  let V : (Σ i, Fin (p i)) → ℕ → Fin n → ℂ := fun x j =>
    (((N x.1 ^ (kk x.1 x.2 - 1 - j)) (w x.1 x.2) : genEigenspace A (lam x.1)) : Fin n → ℂ)
  have hchain : ∀ b, IsJordanChain A (lam (ev b)) (fun j : Fin (kb b) => V (σ.symm b) j) :=
    fun b => isJordanChain_of_nilpotent_restrict A _ _ (N (σ.symm b).1) (hN _) _ _
      (hprop _ _).1 (hprop _ _).2.1 (hprop _ _).2.2
  have hspan : ⊤ ≤ Submodule.span ℂ
      (Set.range fun y : (Σ b, Fin (kb b)) => V (σ.symm y.1) y.2) := by
    intro x _
    obtain ⟨z, ⟨hz, hsum⟩, -⟩ := huniq x
    rw [← hsum]
    refine Submodule.sum_mem _ fun i _ => ?_
    have hWi : genEigenspace A (lam i) ≤ Submodule.span ℂ
        (Set.range fun y : (Σ b, Fin (kb b)) => V (σ.symm y.1) y.2) := by
      rw [← Submodule.map_subtype_top (genEigenspace A (lam i)), ← hsp i, Submodule.map_span]
      refine Submodule.span_mono ?_
      rintro _ ⟨_, ⟨⟨t, j⟩, rfl⟩, rfl⟩
      have hkb : kb (σ ⟨i, t⟩) = kk i t := by
        simp only [kb]
        rw [Equiv.symm_apply_apply]
      refine ⟨⟨σ ⟨i, t⟩, ⟨j, by rw [hkb]; exact j.2⟩⟩, ?_⟩
      simp only [V]
      rw [Equiv.symm_apply_apply]
      rfl
    exact hWi (hz i)
  obtain ⟨M, hdet, hMch, hJ, hA⟩ :=
    exists_jordanMatrix_conj_of_chains A (fun b => lam (ev b)) kb h (fun b j => V (σ.symm b) j)
        hchain hspan
  have hkpos : ∀ b, 0 < kb b := fun b => (hprop _ _).1
  refine ⟨∑ i, p i, ev, kb, h, M, monotone_finSigmaFinEquiv_symm_fst p, hkpos, hdet, hMch,
    hJ, hA, fun i => ?_⟩
  obtain ⟨hi, hiii⟩ := card_jordanBlocks_of_conj A M lam hlam ev kb h hkpos hdet hJ i
  refine ⟨hi, ?_, hiii⟩
  rw [← hdim i, hfr i, Finset.sum_filter]
  rw [σ.symm.sum_comp (fun x : (Σ i, Fin (p i)) => if x.1 = i then kk x.1 x.2 else 0),
    Fintype.sum_sigma, Finset.sum_eq_single i]
  · simp
  · intro i' _ hi'
    simp [hi']
  · simp

end S2

/-! ## From `Foundations/MatrixExp.lean` -/

section S3

open Matrix MeasureTheory intervalIntegral Filter Topology ProbabilityTheory
open scoped Matrix
variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Helper (no book label): the continuous linear map `M ↦ xᵀ M C`. -/
noncomputable def vecMulCLM {l : ℕ} (x : Fin n → ℝ) (C : Matrix (Fin n) (Fin l) ℝ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] (Fin l → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => x ᵥ* (M * C)
      map_add' := fun M N => by simp [Matrix.add_mul, Matrix.vecMul_add]
      map_smul' := fun c M => by simp [Matrix.smul_mul, Matrix.vecMul_smul] }

/-- Helper. -/
lemma vecMulCLM_apply {l : ℕ} (x : Fin n → ℝ) (C : Matrix (Fin n) (Fin l) ℝ) (M) :
    vecMulCLM x C M = x ᵥ* (M * C) := rfl

end S3

/-! ## From `Foundations/Spectrum.lean` -/

section S5

open Matrix MeasureTheory intervalIntegral Filter Topology ProbabilityTheory
open scoped Matrix
variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Helper. -/
lemma ofReal_vecMul_toℂ {k l : ℕ} (x : Fin k → ℝ) (M : Matrix (Fin k) (Fin l) ℝ) :
    (fun i => (x i : ℂ)) ᵥ* complexify M = fun j => ((x ᵥ* M) j : ℂ) := by
  ext j; simp [vecMul, dotProduct, complexify]

/-- Helper. -/
lemma re_vecMul_toℂ {k l : ℕ} (η : Fin k → ℂ) (M : Matrix (Fin k) (Fin l) ℝ) :
    (fun j => ((η ᵥ* complexify M) j).re) = (fun i => (η i).re) ᵥ* M := by
  ext j; simp [vecMul, dotProduct, complexify, Complex.re_sum]

/-- Helper. -/
lemma im_vecMul_toℂ {k l : ℕ} (η : Fin k → ℂ) (M : Matrix (Fin k) (Fin l) ℝ) :
    (fun j => ((η ᵥ* complexify M) j).im) = (fun i => (η i).im) ᵥ* M := by
  ext j; simp [vecMul, dotProduct, complexify, Complex.im_sum]

/-- Helper: `ηᵀM = μηᵀ` implies `ηᵀM^k = μ^kηᵀ`. -/
lemma vecMul_pow_of_eigen {M : Matrix (Fin n) (Fin n) ℂ} {η : Fin n → ℂ} {μ : ℂ}
    (h : η ᵥ* M = μ • η) (k : ℕ) : η ᵥ* M ^ k = μ ^ k • η := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← vecMul_vecMul, ih, smul_vecMul, h, smul_smul, pow_succ]

/-- Helper: a left eigenvalue is in the spectrum. -/
lemma mem_spectrum_of_left_eigvec {M : Matrix (Fin n) (Fin n) ℂ} {η : Fin n → ℂ} {μ : ℂ}
    (hη : η ≠ 0) (h : η ᵥ* M = μ • η) : μ ∈ spectrum ℂ M := by
  rw [spectrum.mem_iff]
  rintro ⟨u, hu⟩
  apply hη
  have h0 : η ᵥ* (u : Matrix (Fin n) (Fin n) ℂ) = 0 := by
    rw [hu, Algebra.algebraMap_eq_smul_one, vecMul_sub, vecMul_smul, vecMul_one, h, sub_self]
  calc η = η ᵥ* ((u : Matrix (Fin n) (Fin n) ℂ) * ↑u⁻¹) := by rw [Units.mul_inv, vecMul_one]
    _ = 0 := by rw [← vecMul_vecMul, h0, zero_vecMul]

end S5

/-! ## From `Model/DT.lean` -/

section S6

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix
variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Helper: closed form `x_N = A^N x₀ + ∑_{k<N} A^{N-1-k} B u_k`. -/
lemma dtState_eq (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) (N : ℕ) :
    dtState A B x₀ u N = (A ^ N) *ᵥ x₀ + ∑ k : Fin N, (A ^ (N - 1 - k) * B) *ᵥ u k := by
  induction N with
  | zero => simp [dtState]
  | succ N ih =>
    rw [dtState, ih, Fin.sum_univ_castSucc, mulVec_add, mulVec_mulVec, ← pow_succ',
      mulVec_sum]
    simp only [Fin.val_castSucc, Fin.val_last, mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ']
    have : ∀ k : Fin N, A ^ (N - 1 - k + 1) = A ^ (N + 1 - 1 - k) := by
      intro k; congr 1; have := k.isLt; omega
    simp only [this, Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.one_mul]
    abel

end S6

/-! ## From `Structure/Controllability.lean` -/

section S9

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix
variable {n m p : ℕ}
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `ControllableOn A B T`: the system `ẋ = Ax + Bu` is controllable on `[0, T]`. For every
initial state `x₀` and final state `x₁` some admissible input `u` has
`finalState A B T x₀ u = x₁`, that is, `x₁ = e^{AT}x₀ + ∫₀ᵀ e^{A(T-τ)}Bu(τ) dτ`.

ControlLib's `IsControllable` is the algebraic notion (the controllability matrix has full
rank). For `T > 0` the two agree: `controllableOn_iff_rank_ctrb` and
`isControllable_iff_controllabilityMatrix_rank_eq`.

DECISION: the inputs are square-integrable rather than the book's piecewise continuous ones (see
`Admissible`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 13.1. -/
@[blueprint "def:controllableOn"
  (title := "Controllability on an interval")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ (the
    columns indexed by a finite set) and $T \in \mathbb{R}$. The system $\dot x = Ax + Bu$ is
    \emph{controllable on $[0, T]$} if for every $x_0, x_1 \in \mathbb{R}^n$ there is an
    admissible input $u$ (\cref{def:admissible}) with
    \[
    x_1 = e^{AT}x_0 + \int_0^T e^{A(T-\tau)}Bu(\tau)\,d\tau ,
    \]
    the final state of \cref{def:finalState}. The book takes $u$ piecewise continuous; here the
    admissible inputs are the square-integrable ones.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~13.1.
  -/)]
def ControllableOn (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) ι ℝ)
    (T : ℝ) : Prop :=
  ∀ x₀ x₁ : Fin n → ℝ, ∃ u, Admissible T u ∧ finalState A B T x₀ u = x₁

/-- `gramian A B T`, the controllability Gramian `W_c(0, T) = ∫₀ᵀ e^{At}BBᵀe^{Aᵀt} dt`, integrated
entry by entry, for every real `T` (oriented integral). This is the second form in the book's
definition; `gramian_eq_shifted` gives the first.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 13.3. -/
@[blueprint "def:gramian"
  (title := "Controllability Gramian")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ (the
    columns indexed by a finite set) and $T \in \mathbb{R}$. The \emph{controllability
    Gramian} of $(A, B)$ on $[0, T]$ is the $n\times n$ matrix
    \[
    W_c(0, T) = \int_0^T e^{At}BB^{\mathsf{T}} e^{A^{\mathsf{T}} t}\,dt ,
    \]
    integrated entry by entry, the integral being oriented for $T < 0$. The book's first form
    $\int_0^T e^{A(T-\tau)}BB^{\mathsf{T}} e^{A^{\mathsf{T}}(T-\tau)}\,d\tau$ is
    \cref{thm:gramian-eq-shifted}.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~13.3.
  -/)]
noncomputable def gramian (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) ι ℝ)
    (T : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∫ t in (0)..T, (NormedSpace.exp ((t : ℝ) • A) * B * Bᵀ * (NormedSpace.exp
      ((t : ℝ) • A))ᵀ) i j

/-- `minEnergyInput A B T z`, the minimum-energy input `u⋆(t) = Bᵀe^{Aᵀ(T-t)}W_c(0, T)⁻¹z` that
steers the state by `z = x₁ - e^{AT}x₀` in time `T`. The inverse is Mathlib's matrix inverse,
which is `0` for a singular Gramian.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 13.3. -/
@[blueprint "def:minEnergyInput"
  (title := "Minimum-energy input")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ (the
    columns indexed by a finite set), $T \in \mathbb{R}$ and $z \in \mathbb{R}^n$. The
    \emph{minimum-energy input} is
    \[
    u^\star(t) = B^{\mathsf{T}} e^{A^{\mathsf{T}}(T-t)}\,W_c(0, T)^{-1}z ,
    \]
    with $W_c(0, T)$ the Gramian (\cref{def:gramian}) and $W_c(0, T)^{-1} = 0$ when the
    Gramian is singular. With $z = x_1 - e^{AT}x_0$ it is the cheapest input transferring $x_0$
    to $x_1$ (\cref{thm:energy-minEnergyInput-le}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~13.3.
  -/)]
noncomputable def minEnergyInput (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) ι ℝ)
    (T : ℝ) (z : Fin n → ℝ) : ℝ → ι → ℝ :=
  fun t => Bᵀ *ᵥ ((NormedSpace.exp (((T - t) : ℝ) • A))ᵀ *ᵥ ((gramian A B T)⁻¹ *ᵥ z))

/-- The infinite-horizon controllability Gramian `W_{c,∞} = ∫₀^∞ e^{At} B Bᵀ e^{Aᵀt} dt`, the
integral taken entry by entry over `(0, ∞)`. An entry whose integrand is not integrable gets the
junk value `0`; when `A` is Hurwitz every entry converges and `W_{c,∞}` is the limit of
`W_c(0, T)` as `T → ∞` (`gramian_tendsto_gramianInf`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 13.4. -/
@[blueprint "def:gramianInf"
  (title := "Infinite-horizon controllability Gramian")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and let $B$ be a real matrix with $n$ rows
    (its columns indexed by any finite set). The \emph{infinite-horizon controllability Gramian}
    of $(A, B)$ is
    \[
    W_{c,\infty} = \int_0^\infty e^{At}BB^{\mathsf{T}}e^{A^{\mathsf{T}} t}\,dt
    \in \mathbb{R}^{n\times n},
    \]
    the integral taken entry by entry over $(0, \infty)$ as a Lebesgue integral; an entry whose
    integrand is not integrable is set to $0$. When $A$ is Hurwitz every entry converges and
    $W_{c,\infty} = \lim_{T\to\infty} W_c(0, T)$ (\cref{thm:gramian-tendsto-gramianInf}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~13.4.
  -/)]
noncomputable def gramianInf (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) ι ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∫ t in Set.Ioi 0, (NormedSpace.exp ((t : ℝ) • A) * B * Bᵀ * (NormedSpace.exp
      ((t : ℝ) • A))ᵀ) i j

/-- The `N`-step controllability matrix `𝒞_N = [B  AB  ⋯  A^{N-1}B]`: its column `(k, j)`, for
`k < N`, is column `j` of `AᵏB`. For `N = n` it is `controllabilityMatrix A B` (definitionally).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Section 13.11. -/
@[blueprint "def:ctrbMatrixN"
  (title := "N-step controllability matrix")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, let $B$ be a real matrix with $n$ rows
    and $m$ columns (indexed by any finite set), and let $N \in \mathbb{N}$. The \emph{$N$-step
    controllability matrix} is the $n \times Nm$ block matrix
    \[
    \mathcal{C}_N = \begin{bmatrix} B & AB & \cdots & A^{N-1}B \end{bmatrix},
    \]
    whose column $(k, j)$, $k < N$, is the $j$-th column of $A^kB$. For $N = n$ it is the
    controllability matrix $\mathcal{C}(A, B)$ (\cref{def:controllabilityMatrix}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Section~13.11.
  -/)]
def ctrbMatrixN (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) ι ℝ) (N : ℕ) :
    Matrix (Fin n) (Fin N × ι) ℝ :=
  Matrix.of fun i p => (A ^ (p.1 : ℕ) * B) i p.2

/-- The reachability operator `𝓛_r` of `(A, B)` on `[0, T]`:
`𝓛_r u = ∫₀ᵀ e^{A(T-τ)}Bu(τ) dτ ∈ ℝⁿ` for an input signal `u : ℝ → ℝ^ι`. It is defined on every
signal (the integral is `0` when the integrand is not integrable) and is linear on the admissible
inputs (`reachOp_smul_add_smul`), the library's input space `𝒰_T` (`Admissible`: square
integrable on `(0, T]`, where the book takes piecewise continuous inputs).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 13.2. -/
@[blueprint "def:reachOp"
  (title := "Reachability operator")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ (the
    columns indexed by a finite set) and $T \in \mathbb{R}$. The \emph{reachability operator} of
    $(A, B)$ on $[0, T]$ maps a signal $u : \mathbb{R} \to \mathbb{R}^m$ to
    \[
    \mathcal L_r(u) = \int_0^T e^{A(T-\tau)}Bu(\tau)\,d\tau \in \mathbb{R}^n ,
    \]
    the integral being taken to be $0$ when the integrand is not integrable. The book defines
    $\mathcal L_r$ on the space $\mathcal U_T$ of piecewise continuous inputs, with inner product
    $\langle u, v\rangle = \int_0^T u(t)^{\mathsf T} v(t)\,dt$; here $\mathcal U_T$ is the set
    of admissible (square-integrable) inputs (\cref{def:admissible}), on which $\mathcal L_r$
    is linear (\cref{thm:reachOp-smul-add-smul}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~13.2.
  -/)]
noncomputable def reachOp (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) ι ℝ)
    (T : ℝ) (u : ℝ → ι → ℝ) : Fin n → ℝ :=
  ∫ τ in (0)..T, NormedSpace.exp (((T - τ) : ℝ) • A) *ᵥ (B *ᵥ u τ)

/-- The adjoint `𝓛_r^*` of the reachability operator: it maps `z ∈ ℝⁿ` to the signal
`t ↦ Bᵀ(e^{A(T-t)})ᵀz = Bᵀe^{Aᵀ(T-t)}z`. That it is the adjoint of `reachOp` is
`reachOp_dotProduct_eq_integral_reachAdj`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 13.1. -/
@[blueprint "def:reachAdj"
  (title := "Adjoint of the reachability operator")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ (the
    columns indexed by a finite set) and $T \in \mathbb{R}$. The \emph{adjoint of the
    reachability operator} $\mathcal L_r$ (\cref{def:reachOp}) maps $z \in \mathbb{R}^n$ to the
    signal $\mathcal L_r^* z : \mathbb{R} \to \mathbb{R}^m$,
    \[
    (\mathcal L_r^* z)(t) = B^{\mathsf T}\bigl(e^{A(T-t)}\bigr)^{\mathsf T} z
    = B^{\mathsf T} e^{A^{\mathsf T}(T-t)} z \qquad (t \in \mathbb{R}) .
    \]
    It satisfies $\mathcal L_r(u)^{\mathsf T} z = \int_0^T u(t)^{\mathsf T}(\mathcal L_r^*
    z)(t)\,dt$ for every admissible $u$ (\cref{thm:reachOp-dotProduct-eq-integral-reachAdj}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~13.1.
  -/)]
noncomputable def reachAdj (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) ι ℝ)
    (T : ℝ) (z : Fin n → ℝ) : ℝ → ι → ℝ :=
  fun t => Bᵀ *ᵥ ((NormedSpace.exp (((T - t) : ℝ) • A))ᵀ *ᵥ z)

/-- For `T ≥ 0` the Gramian `W_c(0, T)` is positive semidefinite (in particular symmetric).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), remark after Definition 13.3. -/
@[blueprint "thm:gramian-posSemidef"
  (title := "The Gramian is positive semidefinite")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $T \ge 0$. Then $W_c(0, T)$ (\cref{def:gramian}) is symmetric positive semidefinite.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    remark after Definition~13.3.
  -/)
  (proof := /-- The integrand
    $e^{At}BB^{\mathsf{T}} e^{A^{\mathsf{T}} t} = (e^{At}B)(e^{At}B)^{\mathsf{T}}$ is symmetric,
    so $W_c(0, T)$ is symmetric, and for every $x$,
    $x^{\mathsf{T}} W_c(0, T)x = \int_0^T \lVert B^{\mathsf{T}} e^{A^{\mathsf{T}} t}x\rVert_2^2\,dt
    \ge 0$ since $T \ge 0$. -/)]
theorem gramian_posSemidef (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {T : ℝ} (hT : 0 ≤ T) : (gramian A B T).PosSemidef := by
  set f : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t => NormedSpace.exp ((t : ℝ) • A) * B * Bᵀ *
      (NormedSpace.exp ((t : ℝ) • A))ᵀ with hf
  have hfT : ∀ t, (f t)ᵀ = f t := by
    intro t; simp only [hf, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  have hcont : Continuous f :=
    ((((continuous_expm A).matrix_mul continuous_const).matrix_mul continuous_const).matrix_mul
      (continuous_expm A).matrix_transpose)
  have hint : ∀ i j, IntervalIntegrable (fun t => f t i j) MeasureTheory.volume 0 T :=
    fun i j => (hcont.matrix_elem i j).intervalIntegrable 0 T
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i j
    simp only [conjTranspose_apply, star_trivial, gramian, of_apply]
    congr 1; ext t
    exact congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) (hfT t)
  · have hq : star x ⬝ᵥ (gramian A B T *ᵥ x) = ∫ t in (0)..T, x ⬝ᵥ (f t *ᵥ x) := by
      simp only [star_trivial, dotProduct, mulVec, gramian, of_apply]
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
        · simp only [intervalIntegral.integral_mul_const]; rfl
        · exact fun j _ => (hint i j).mul_const _
      · intro i _
        have h := (IntervalIntegrable.sum Finset.univ fun j _ => (hint i j).mul_const (x j))
        simpa only [Finset.sum_fn] using h.const_mul (x i)
    rw [hq]
    refine intervalIntegral.integral_nonneg hT fun t _ => ?_
    have : f t = (NormedSpace.exp ((t : ℝ) • A) * B) * (NormedSpace.exp ((t : ℝ) • A) * B)ᵀ := by
      simp only [hf, transpose_mul, Matrix.mul_assoc]
    rw [this, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

/-- Helper: if `xᵀA^kB = 0` for every `k`, then `xᵀe^{At}B = 0` for every `t`. -/
lemma vecMul_expm_eq_zero (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x : Fin n → ℝ) (h : ∀ k : ℕ, x ᵥ* (A ^ k * B) = 0) (t : ℝ) :
    x ᵥ* (NormedSpace.exp ((t : ℝ) • A) * B) = 0 := by
  have hs := (vecMulCLM x B).hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • A))
  have h0 : (fun k : ℕ => vecMulCLM x B (((k.factorial : ℝ)⁻¹) • (t • A) ^ k)) = 0 := by
    funext k
    rw [vecMulCLM_apply, smul_pow, smul_smul, Matrix.smul_mul, Matrix.vecMul_smul, h k,
      smul_zero, Pi.zero_apply]
  rw [h0] at hs
  exact hs.unique hasSum_zero

/-- Helper: if `xᵀe^{At}B = 0` on `[0,T]` with `T > 0`, then `xᵀA^kB = 0` for every `k`. -/
lemma vecMul_pow_eq_zero (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x : Fin n → ℝ) {T : ℝ} (hT : 0 < T)
    (h : ∀ t ∈ Set.Icc 0 T, x ᵥ* (NormedSpace.exp ((t : ℝ) • A) * B) = 0) (k : ℕ) :
    x ᵥ* (A ^ k * B) = 0 := by
  have key : ∀ k : ℕ, ∀ t ∈ Set.Ioo 0 T, vecMulCLM x (A ^ k * B) (NormedSpace.exp ((t : ℝ) • A)) =
      0 := by
    intro k
    induction k with
    | zero =>
      intro t ht
      simpa [vecMulCLM_apply] using h t (Set.Ioo_subset_Icc_self ht)
    | succ k ih =>
      intro t ht
      have hd : HasDerivAt (fun s => vecMulCLM x (A ^ k * B) (NormedSpace.exp ((s : ℝ) • A)))
          (vecMulCLM x (A ^ k * B) (NormedSpace.exp ((t : ℝ) • A) * A)) t :=
        (vecMulCLM x (A ^ k * B)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_expm A t)
      have hev : (fun s => vecMulCLM x (A ^ k * B) (NormedSpace.exp ((s : ℝ) • A))) =ᶠ[nhds t] fun
          _ => 0 :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs => ih s hs
      have h0 : HasDerivAt (fun s => vecMulCLM x (A ^ k * B) (NormedSpace.exp ((s : ℝ) • A))) 0 t :=
        (hasDerivAt_const t (0 : Fin m → ℝ)).congr_of_eventuallyEq hev
      have := hd.unique h0
      rwa [vecMulCLM_apply, Matrix.mul_assoc, ← Matrix.mul_assoc A, ← pow_succ'] at this
  have hcont : Continuous fun s => vecMulCLM x (A ^ k * B) (NormedSpace.exp ((s : ℝ) • A)) :=
    (vecMulCLM x (A ^ k * B)).continuous.comp (continuous_expm A)
  have hcl := (Set.EqOn.closure (f := fun s => vecMulCLM x (A ^ k * B) (NormedSpace.exp ((s : ℝ) •
      A)))
    (g := fun _ => 0) (key k) hcont continuous_const)
  rw [closure_Ioo hT.ne] at hcl
  have := hcl (Set.left_mem_Icc.mpr hT.le)
  simpa [vecMulCLM_apply] using this

/-- Helper: `xᵀ W_c x = ∫₀ᵀ ‖Bᵀe^{Aᵀt}x‖² dt`. -/
lemma gramian_quad (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (T : ℝ)
    (x : Fin n → ℝ) :
    x ⬝ᵥ (gramian A B T *ᵥ x) =
      ∫ t in (0)..T, (x ᵥ* (NormedSpace.exp ((t : ℝ) • A) * B)) ⬝ᵥ (x ᵥ* (NormedSpace.exp ((t : ℝ)
          • A) * B)) := by
  set f : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t => NormedSpace.exp ((t : ℝ) • A) * B * Bᵀ *
      (NormedSpace.exp ((t : ℝ) • A))ᵀ with hf
  have hcont : Continuous f :=
    ((((continuous_expm A).matrix_mul continuous_const).matrix_mul continuous_const).matrix_mul
      (continuous_expm A).matrix_transpose)
  have hint : ∀ i j, IntervalIntegrable (fun t => f t i j) MeasureTheory.volume 0 T :=
    fun i j => (hcont.matrix_elem i j).intervalIntegrable 0 T
  have hq : x ⬝ᵥ (gramian A B T *ᵥ x) = ∫ t in (0)..T, x ⬝ᵥ (f t *ᵥ x) := by
    simp only [dotProduct, mulVec, gramian, of_apply]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
      · simp only [intervalIntegral.integral_mul_const]; rfl
      · exact fun j _ => (hint i j).mul_const _
    · intro i _
      have h := (IntervalIntegrable.sum Finset.univ fun j _ => (hint i j).mul_const (x j))
      simpa only [Finset.sum_fn] using h.const_mul (x i)
  rw [hq]
  congr 1; ext t
  have : f t = (NormedSpace.exp ((t : ℝ) • A) * B) * (NormedSpace.exp ((t : ℝ) • A) * B)ᵀ := by
    simp only [hf, transpose_mul, Matrix.mul_assoc]
  rw [this, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, mulVec_transpose]

/-- Helper: for `T > 0`, `xᵀ W_c x = 0` iff `xᵀ e^{At} B = 0` on `[0,T]`. -/
lemma gramian_quad_eq_zero_iff (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {T : ℝ} (hT : 0 < T) (x : Fin n → ℝ) :
    x ⬝ᵥ (gramian A B T *ᵥ x) = 0 ↔ ∀ t ∈ Set.Icc 0 T, x ᵥ* (NormedSpace.exp ((t : ℝ) • A) * B) = 0
        := by
  have hv : Continuous fun t => x ᵥ* (NormedSpace.exp ((t : ℝ) • A) * B) :=
    (vecMulCLM x B).continuous.comp (continuous_expm A)
  have hg : Continuous fun t => (x ᵥ* (NormedSpace.exp ((t : ℝ) • A) * B)) ⬝ᵥ (x ᵥ*
      (NormedSpace.exp ((t : ℝ) • A) * B)) :=
    hv.dotProduct hv
  rw [gramian_quad]
  constructor
  · intro h0
    rw [intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae
      (f := fun t => (x ᵥ* (NormedSpace.exp ((t : ℝ) • A) * B)) ⬝ᵥ (x ᵥ* (NormedSpace.exp ((t : ℝ)
          • A) * B))) hT.le
      (Filter.Eventually.of_forall fun t => by
        exact Fintype.sum_nonneg fun i => mul_self_nonneg _)
      (hg.intervalIntegrable 0 T)] at h0
    have hIcc := Measure.restrict_congr_set (μ := volume) (Ioc_ae_eq_Icc (a := (0 : ℝ)) (b := T))
    rw [hIcc] at h0
    have := Measure.eqOn_Icc_of_ae_eq volume hT.ne h0 hg.continuousOn continuousOn_const
    intro t ht
    exact dotProduct_self_eq_zero.mp (this ht)
  · intro h
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)), intervalIntegral.integral_zero]
    intro t ht
    rw [Set.uIcc_of_le hT.le] at ht
    simp [h t ht]

/-- Helper: `W_c w = ∫₀ᵀ e^{At}BBᵀe^{Aᵀt} w dt`. -/
lemma gramian_mulVec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (T : ℝ)
    (w : Fin n → ℝ) :
    gramian A B T *ᵥ w = ∫ t in (0)..T, (NormedSpace.exp ((t : ℝ) • A) * B * Bᵀ * (NormedSpace.exp
        ((t : ℝ) • A))ᵀ) *ᵥ w := by
  have hF : Continuous fun t => NormedSpace.exp ((t : ℝ) • A) * B * Bᵀ * (NormedSpace.exp ((t : ℝ)
      • A))ᵀ :=
    ((((continuous_expm A).matrix_mul continuous_const).matrix_mul continuous_const).matrix_mul
      (continuous_expm A).matrix_transpose)
  have hg : Continuous fun t => (NormedSpace.exp ((t : ℝ) • A) * B * Bᵀ * (NormedSpace.exp ((t : ℝ)
      • A))ᵀ) *ᵥ w :=
    hF.matrix_mulVec continuous_const
  ext i
  have := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).intervalIntegral_comp_comm
    (hg.intervalIntegrable (μ := volume) 0 T)
  simp only [ContinuousLinearMap.proj_apply] at this
  rw [← this]
  simp only [mulVec, dotProduct, gramian, of_apply]
  rw [intervalIntegral.integral_finsetSum]
  · simp only [intervalIntegral.integral_mul_const]
  · exact fun j _ => ((hF.matrix_elem i j).intervalIntegrable 0 T).mul_const _

/-- If the Gramian `W_c(0, T)` is invertible, the input
`u(t) = Bᵀe^{Aᵀ(T-t)}W_c(0, T)⁻¹(x₁ - e^{AT}x₀)` steers `x₀` to `x₁` in time `T`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 13.3. -/
@[blueprint "thm:finalState-steer"
  (title := "The minimum-energy input steers the state")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $T \in \mathbb{R}$, and suppose $W_c(0, T)$ (\cref{def:gramian}) is invertible. For
    $x_0, x_1 \in \mathbb{R}^n$, the input
    \[
    u(t) = B^{\mathsf{T}} e^{A^{\mathsf{T}}(T-t)}\,W_c(0, T)^{-1}\bigl(x_1 - e^{AT}x_0\bigr)
    \]
    has final state (\cref{def:finalState})
    $e^{AT}x_0 + \int_0^T e^{A(T-\tau)}Bu(\tau)\,d\tau = x_1$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~13.3.
  -/)
  (proof := /-- With $z = x_1 - e^{AT}x_0$, the integral is
    $\bigl(\int_0^T e^{A(T-\tau)}BB^{\mathsf{T}} e^{A^{\mathsf{T}}(T-\tau)}\,d\tau\bigr)
    W_c(0, T)^{-1}z$, and the substitution $t = T - \tau$ turns the bracket into $W_c(0, T)$.
    So the final state is $e^{AT}x_0 + z = x_1$. -/)]
lemma finalState_steer (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (T : ℝ) (hW : IsUnit (gramian A B T).det) (x₀ x₁ : Fin n → ℝ) :
    finalState A B T x₀ (fun t => Bᵀ *ᵥ ((NormedSpace.exp (((T - t) : ℝ) • A))ᵀ *ᵥ
      ((gramian A B T)⁻¹ *ᵥ (x₁ - NormedSpace.exp ((T : ℝ) • A) *ᵥ x₀)))) = x₁ := by
  set w := (gramian A B T)⁻¹ *ᵥ (x₁ - NormedSpace.exp ((T : ℝ) • A) *ᵥ x₀)
  have hint : (∫ τ in (0)..T, NormedSpace.exp (((T - τ) : ℝ) • A) *ᵥ (B *ᵥ (Bᵀ *ᵥ ((NormedSpace.exp
      (((T - τ) : ℝ) • A))ᵀ *ᵥ w)))) =
      gramian A B T *ᵥ w := by
    rw [gramian_mulVec]
    have := intervalIntegral.integral_comp_sub_left
      (fun s => (NormedSpace.exp ((s : ℝ) • A) * B * Bᵀ * (NormedSpace.exp ((s : ℝ) • A))ᵀ) *ᵥ w)
          (a := 0) (b := T) T
    simp only [sub_self, sub_zero] at this
    rw [← this]
    congr 1; ext τ
    simp only [mulVec_mulVec, Matrix.mul_assoc]
  rw [finalState, hint, mulVec_mulVec, Matrix.mul_nonsing_inv _ hW, one_mulVec,
    add_sub_cancel]

/-- For `T > 0`, `ẋ = Ax + Bu` is controllable on `[0, T]` iff the Gramian `W_c(0, T)` is
positive definite.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 13.2. -/
@[blueprint "thm:controllableOn-iff-gramian-posDef"
  (title := "Gramian test for controllability")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $T > 0$. The system $\dot x = Ax + Bu$ is controllable on $[0, T]$
    (\cref{def:controllableOn}) if and only if $W_c(0, T) > 0$ (\cref{def:gramian}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~13.2.
  -/)
  (proof := /-- If $W_c(0, T) > 0$ it is invertible, and the continuous, hence admissible,
    input of \cref{thm:finalState-steer} steers any $x_0$ to any $x_1$. Conversely, suppose the
    system is controllable and $x^{\mathsf{T}} W_c(0, T)x = 0$. Then
    $\int_0^T \lVert B^{\mathsf{T}} e^{A^{\mathsf{T}} t}x\rVert_2^2\,dt = 0$, so
    $x^{\mathsf{T}} e^{At}B = 0$ on $[0, T]$. Steer $0$ to $x$ with an admissible $u$:
    $x^{\mathsf{T}} x = \int_0^T x^{\mathsf{T}} e^{A(T-\tau)}Bu(\tau)\,d\tau = 0$, so $x = 0$.
    Since $W_c(0, T) \ge 0$ (\cref{thm:gramian-posSemidef}), it is positive definite. -/)]
theorem controllableOn_iff_gramian_posDef (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {T : ℝ} (hT : 0 < T) :
    ControllableOn A B T ↔ (gramian A B T).PosDef := by
  constructor
  · intro hc
    have hpsd := gramian_posSemidef A B hT.le
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hpsd.1 fun x hx => ?_
    refine lt_of_le_of_ne (hpsd.dotProduct_mulVec_nonneg x) fun h0 => hx ?_
    rw [star_trivial] at h0
    have hz := (gramian_quad_eq_zero_iff A B hT x).mp h0.symm
    obtain ⟨u, -, hu⟩ := hc 0 x
    let L : (Fin n → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun v => x ⬝ᵥ v
        map_add' := dotProduct_add x
        map_smul' := fun c v => dotProduct_smul c x v }
    have hxx : x ⬝ᵥ x = 0 := by
      conv_lhs => arg 2; rw [← hu]
      rw [finalState, mulVec_zero, zero_add]
      by_cases hi : IntervalIntegrable (fun τ => NormedSpace.exp (((T - τ) : ℝ) • A) *ᵥ (B *ᵥ u τ))
          volume 0 T
      · have h1 : x ⬝ᵥ (∫ τ in (0)..T, NormedSpace.exp (((T - τ) : ℝ) • A) *ᵥ (B *ᵥ u τ)) =
            ∫ τ in (0)..T, x ⬝ᵥ (NormedSpace.exp (((T - τ) : ℝ) • A) *ᵥ (B *ᵥ u τ)) :=
          (L.intervalIntegral_comp_comm hi).symm
        rw [h1, intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)),
          intervalIntegral.integral_zero]
        intro τ hτ
        rw [Set.uIcc_of_le hT.le] at hτ
        simp only [mulVec_mulVec, dotProduct_mulVec]
        rw [hz (T - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩, zero_dotProduct]
      · rw [intervalIntegral.integral_undef hi, dotProduct_zero]
    exact dotProduct_self_eq_zero.mp hxx
  · intro hW x₀ x₁
    refine ⟨_, admissible_of_continuous ?_ T,
      finalState_steer A B T (isUnit_iff_ne_zero.mpr hW.det_pos.ne') x₀ x₁⟩
    have hE : Continuous fun t => (NormedSpace.exp (((T - t) : ℝ) • A))ᵀ :=
      ((continuous_expm A).comp (continuous_const.sub continuous_id)).matrix_transpose
    exact continuous_const.matrix_mulVec (hE.matrix_mulVec continuous_const)

/-- Helper: for `T > 0`, `W_c(0,T) > 0` iff no `x ≠ 0` has `xᵀA^kB = 0` for all `k`. -/
lemma gramian_posDef_iff (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {T : ℝ} (hT : 0 < T) :
    (gramian A B T).PosDef ↔ ∀ x : Fin n → ℝ, (∀ k : ℕ, x ᵥ* (A ^ k * B) = 0) → x = 0 := by
  have hpsd := gramian_posSemidef A B hT.le
  constructor
  · intro hW x hx
    by_contra hne
    have hpos := hW.dotProduct_mulVec_pos hne
    rw [star_trivial, (gramian_quad_eq_zero_iff A B hT x).mpr
      fun t _ => vecMul_expm_eq_zero A B x hx t] at hpos
    exact lt_irrefl _ hpos
  · intro H
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hpsd.1 fun x hx => ?_
    refine lt_of_le_of_ne (hpsd.dotProduct_mulVec_nonneg x) fun h0 => hx (H x ?_)
    rw [star_trivial] at h0
    exact vecMul_pow_eq_zero A B x hT ((gramian_quad_eq_zero_iff A B hT x).mp h0.symm)

/-- Helper: `uStar(τ) = (W_c⁻¹ z)ᵀ e^{A(T-τ)} B`. -/
lemma minEnergyInput_eq (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (T : ℝ)
    (z : Fin n → ℝ) (τ : ℝ) :
    minEnergyInput A B T z τ = ((gramian A B T)⁻¹ *ᵥ z) ᵥ* (NormedSpace.exp (((T - τ) : ℝ) • A) *
        B) := by
  rw [minEnergyInput, mulVec_mulVec, ← transpose_mul, mulVec_transpose]

/-- Helper. -/
lemma continuous_minEnergyInput (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (T : ℝ) (z : Fin n → ℝ) : Continuous (minEnergyInput A B T z) := by
  have hE : Continuous fun t => (NormedSpace.exp (((T - t) : ℝ) • A))ᵀ :=
    ((continuous_expm A).comp (continuous_const.sub continuous_id)).matrix_transpose
  exact continuous_const.matrix_mulVec (hE.matrix_mulVec continuous_const)

/-- If the Gramian `W_c(0, T)` is invertible, the minimum-energy input
`u⋆(t) = Bᵀe^{Aᵀ(T-t)}W_c(0, T)⁻¹z` has energy `zᵀW_c(0, T)⁻¹z`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 13.3. -/
@[blueprint "thm:energy-minEnergyInput"
  (title := "Energy of the minimum-energy input")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $T \in \mathbb{R}$, and suppose $W_c(0, T)$ (\cref{def:gramian}) is invertible. For every
    $z \in \mathbb{R}^n$ the minimum-energy input $u^\star$ (\cref{def:minEnergyInput}) has
    energy (\cref{def:energy})
    \[
    \int_0^T u^\star(t)^{\mathsf{T}} u^\star(t)\,dt = z^{\mathsf{T}} W_c(0, T)^{-1}z .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~13.3.
  -/)
  (proof := /-- With $w = W_c(0, T)^{-1}z$,
    $u^\star(t)^{\mathsf{T}} u^\star(t) = w^{\mathsf{T}} e^{A(T-t)}BB^{\mathsf{T}}
    e^{A^{\mathsf{T}}(T-t)}w$. Integrating and substituting $s = T - t$ gives
    $w^{\mathsf{T}} W_c(0, T)w = z^{\mathsf{T}} W_c(0, T)^{-1}z$, the Gramian being
    symmetric. -/)]
lemma energy_minEnergyInput (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (T : ℝ) (hW : IsUnit (gramian A B T).det) (z : Fin n → ℝ) :
    energy T (minEnergyInput A B T z) = z ⬝ᵥ ((gramian A B T)⁻¹ *ᵥ z) := by
  set w := (gramian A B T)⁻¹ *ᵥ z
  have h1 := intervalIntegral.integral_comp_sub_left
    (fun s => (w ᵥ* (NormedSpace.exp ((s : ℝ) • A) * B)) ⬝ᵥ (w ᵥ* (NormedSpace.exp ((s : ℝ) • A) *
        B))) (a := 0) (b := T) T
  simp only [sub_self, sub_zero] at h1
  rw [energy]
  simp only [minEnergyInput_eq]
  rw [h1, ← gramian_quad, mulVec_mulVec, Matrix.mul_nonsing_inv _ hW, one_mulVec,
    dotProduct_comm]

/-- Helper: every admissible input steering `x₀` to `x₁` has energy
`energy uStar + ∫ ‖u - uStar‖²` (the cross term vanishes). -/
lemma energy_eq_add (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {T : ℝ} (hT : 0 < T) (hW : IsUnit (gramian A B T).det) (x₀ x₁ : Fin n → ℝ)
    (u : ℝ → Fin m → ℝ) (hu : Admissible T u) (hfu : finalState A B T x₀ u = x₁) :
    let uStar := minEnergyInput A B T (x₁ - NormedSpace.exp ((T : ℝ) • A) *ᵥ x₀)
    energy T u = energy T uStar + ∫ τ in (0)..T, (u τ - uStar τ) ⬝ᵥ (u τ - uStar τ) ∧
      IntervalIntegrable (fun τ => (u τ - uStar τ) ⬝ᵥ (u τ - uStar τ)) volume 0 T := by
  intro uStar
  set z := x₁ - NormedSpace.exp ((T : ℝ) • A) *ᵥ x₀
  set w := (gramian A B T)⁻¹ *ᵥ z
  have hsc : Continuous uStar := continuous_minEnergyInput A B T z
  have hsA : Admissible T uStar := admissible_of_continuous hsc T
  set v : ℝ → Fin m → ℝ := fun τ => u τ - uStar τ with hv
  have hvL2 : MemLp v 2 (volume.restrict (Set.Ioc 0 T)) := hu.sub hsA
  have hvI : IntegrableOn v (Set.Ioc 0 T) := hvL2.integrable one_le_two
  have hiSS : IntervalIntegrable (fun τ => uStar τ ⬝ᵥ uStar τ) volume 0 T :=
    (hsc.dotProduct hsc).intervalIntegrable 0 T
  have hiSv : IntervalIntegrable (fun τ => uStar τ ⬝ᵥ v τ) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr (integrableOn_dotProduct hsc hvI)
  have hivv : IntervalIntegrable (fun τ => v τ ⬝ᵥ v τ) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
    have : (fun τ => v τ ⬝ᵥ v τ) = fun τ => ∑ j, v τ j ^ 2 := by
      ext τ; simp [dotProduct, sq]
    rw [this]
    exact integrable_finsetSum _ fun j _ => (hvL2.eval j).integrable_sq
  -- the cross term vanishes
  have hG : Continuous fun τ => NormedSpace.exp (((T - τ) : ℝ) • A) * B :=
    ((continuous_expm A).comp (continuous_const.sub continuous_id)).matrix_mul continuous_const
  have hdrive : ∀ u' : ℝ → Fin m → ℝ, finalState A B T x₀ u' = x₁ →
      (∫ τ in (0)..T, (NormedSpace.exp (((T - τ) : ℝ) • A) * B) *ᵥ u' τ) = z := by
    intro u' h'
    rw [finalState] at h'
    simp only [← mulVec_mulVec]
    change _ = x₁ - NormedSpace.exp ((T : ℝ) • A) *ᵥ x₀
    rw [← h', add_sub_cancel_left]
  have hcross : (∫ τ in (0)..T, uStar τ ⬝ᵥ v τ) = 0 := by
    have hGv : IntervalIntegrable (fun τ => (NormedSpace.exp (((T - τ) : ℝ) • A) * B) *ᵥ v τ)
        volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr (integrableOn_mulVec hG hvI)
    let L : (Fin n → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun y => w ⬝ᵥ y
        map_add' := dotProduct_add w
        map_smul' := fun c y => dotProduct_smul c w y }
    have h1 : (∫ τ in (0)..T, uStar τ ⬝ᵥ v τ) =
        w ⬝ᵥ ∫ τ in (0)..T, (NormedSpace.exp (((T - τ) : ℝ) • A) * B) *ᵥ v τ := by
      rw [← show (∫ τ in (0)..T, w ⬝ᵥ ((NormedSpace.exp (((T - τ) : ℝ) • A) * B) *ᵥ v τ)) =
          w ⬝ᵥ ∫ τ in (0)..T, (NormedSpace.exp (((T - τ) : ℝ) • A) * B) *ᵥ v τ from
              L.intervalIntegral_comp_comm hGv]
      congr 1; ext τ
      change minEnergyInput A B T z τ ⬝ᵥ v τ = _
      rw [minEnergyInput_eq, dotProduct_mulVec]
    have hiu : IntervalIntegrable (fun τ => (NormedSpace.exp (((T - τ) : ℝ) • A) * B) *ᵥ u τ)
        volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr
        (integrableOn_mulVec hG (admissible_integrableOn hu))
    have his : IntervalIntegrable (fun τ => (NormedSpace.exp (((T - τ) : ℝ) • A) * B) *ᵥ uStar τ)
        volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr
        (integrableOn_mulVec hG (admissible_integrableOn hsA))
    rw [h1]
    simp only [hv, mulVec_sub]
    rw [intervalIntegral.integral_sub hiu his, hdrive u hfu,
      hdrive uStar (finalState_steer A B T hW x₀ x₁), sub_self, dotProduct_zero]
  refine ⟨?_, hivv⟩
  have hexp : ∀ τ, u τ ⬝ᵥ u τ = uStar τ ⬝ᵥ uStar τ + 2 * (uStar τ ⬝ᵥ v τ) + v τ ⬝ᵥ v τ := by
    intro τ
    have : u τ = uStar τ + v τ := by simp [hv]
    rw [this]
    simp only [add_dotProduct, dotProduct_add, dotProduct_comm (v τ) (uStar τ)]
    ring
  rw [energy, energy]
  simp only [hexp]
  rw [intervalIntegral.integral_add (hiSS.add (hiSv.const_mul 2)) hivv,
    intervalIntegral.integral_add hiSS (hiSv.const_mul 2), intervalIntegral.integral_const_mul,
    hcross, mul_zero, add_zero]

/-- `l13:thm:minenergy` — with `z = x(T) − e^{AT}x(0)`: `uStar` is admissible, steers
`x₀` to `x₁`, has energy `zᵀ W_c⁻¹ z`, and every other admissible input that
steers `x₀` to `x₁` uses at least as much energy. -/
private theorem minEnergy (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {T : ℝ} (hT : 0 < T) (hc : ControllableOn A B T) (x₀ x₁ : Fin n → ℝ) :
    let z := x₁ - NormedSpace.exp ((T : ℝ) • A) *ᵥ x₀
    let uStar := minEnergyInput A B T z
    Admissible T uStar ∧ finalState A B T x₀ uStar = x₁ ∧
      energy T uStar = z ⬝ᵥ ((gramian A B T)⁻¹ *ᵥ z) ∧
      ∀ u, Admissible T u → finalState A B T x₀ u = x₁ → energy T uStar ≤ energy T u := by
  intro z uStar
  have hW : IsUnit (gramian A B T).det :=
    isUnit_iff_ne_zero.mpr ((controllableOn_iff_gramian_posDef A B hT).mp hc).det_pos.ne'
  refine ⟨admissible_of_continuous (continuous_minEnergyInput A B T z) T,
    finalState_steer A B T hW x₀ x₁, energy_minEnergyInput A B T hW z, fun u hu hfu => ?_⟩
  obtain ⟨hsplit, -⟩ := energy_eq_add A B hT hW x₀ x₁ u hu hfu
  rw [hsplit]
  have : 0 ≤ ∫ τ in (0)..T, (u τ - uStar τ) ⬝ᵥ (u τ - uStar τ) :=
    intervalIntegral.integral_nonneg hT.le fun τ _ =>
      Fintype.sum_nonneg fun j => mul_self_nonneg _
  linarith

/-- If `ẋ = Ax + Bu` is controllable on `[0, T]`, `T > 0`, the minimum-energy input is the
unique cheapest one: every admissible input that steers `x₀` to `x₁` with the same energy as
`u⋆` equals `u⋆` almost everywhere on `(0, T]`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 13.3. -/
@[blueprint "thm:minEnergy-unique"
  (title := "The minimum-energy input is unique")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $T > 0$, and let $\dot x = Ax + Bu$ be controllable on $[0, T]$
    (\cref{def:controllableOn}). Let $x_0, x_1 \in \mathbb{R}^n$, $z = x_1 - e^{AT}x_0$ and
    $u^\star(t) = B^{\mathsf{T}} e^{A^{\mathsf{T}}(T-t)}\,W_c(0, T)^{-1}z$
    (\cref{def:minEnergyInput}). If $u$ is admissible (\cref{def:admissible}), has final state
    $x_1$ from $x_0$ (\cref{def:finalState}), and has the same energy as $u^\star$
    (\cref{def:energy}), then $u = u^\star$ almost everywhere on $(0, T]$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~13.3.
  -/)
  (proof := /-- As in \cref{thm:energy-minEnergyInput-le}, the energy of $u$ is the energy of
    $u^\star$ plus the energy of $d = u - u^\star$. So
    $\int_0^T d(t)^{\mathsf{T}} d(t)\,dt = 0$, and a nonnegative integrable function with zero
    integral vanishes almost everywhere. -/)]
theorem minEnergy_unique (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {T : ℝ} (hT : 0 < T) (hc : ControllableOn A B T) (x₀ x₁ : Fin n → ℝ) :
    let z := x₁ - NormedSpace.exp ((T : ℝ) • A) *ᵥ x₀
    let uStar := minEnergyInput A B T z
    ∀ u, Admissible T u → finalState A B T x₀ u = x₁ → energy T u = energy T uStar →
      u =ᵐ[volume.restrict (Set.Ioc 0 T)] uStar := by
  intro z uStar u hu hfu heq
  have hW : IsUnit (gramian A B T).det :=
    isUnit_iff_ne_zero.mpr ((controllableOn_iff_gramian_posDef A B hT).mp hc).det_pos.ne'
  obtain ⟨hsplit, hint⟩ := energy_eq_add A B hT hW x₀ x₁ u hu hfu
  have h0 : ∫ τ in (0)..T, (u τ - uStar τ) ⬝ᵥ (u τ - uStar τ) = 0 := by linarith
  rw [intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hT.le
    (Filter.Eventually.of_forall fun τ => by exact Fintype.sum_nonneg fun j => mul_self_nonneg _)
    hint] at h0
  filter_upwards [h0] with τ hτ
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp hτ)

/-- Helper: `A^k B w` lies in the range of `𝒞(A,B)` for every `k`. -/
lemma pow_mul_mulVec_mem_range (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (k : ℕ) (w : Fin m → ℝ) :
    (A ^ k * B) *ᵥ w ∈ LinearMap.range (controllabilityMatrix A B).mulVecLin := by
  have hlow : ∀ i : Fin n, (A ^ (i : ℕ) * B) *ᵥ w ∈ LinearMap.range (controllabilityMatrix A
      B).mulVecLin := by
    intro i
    refine ⟨fun p => if p.1 = i then w p.2 else 0, ?_⟩
    ext r
    simp only [mulVecLin_apply, controllabilityMatrix, mulVec, dotProduct, of_apply,
      Fintype.sum_prod_type, mul_ite, mul_zero]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  obtain ⟨c, hc⟩ := pow_eq_sum_range A k
  rw [hc, Matrix.sum_mul, Matrix.sum_mulVec]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [Matrix.smul_mul, Matrix.smul_mulVec]
  exact Submodule.smul_mem _ _ (hlow ⟨i, Finset.mem_range.mp hi⟩)

/-- Helper (Cayley–Hamilton): `xᵀA^kB = 0` for `k < n` implies it for all `k`. -/
lemma vecMul_pow_of_lt (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x : Fin n → ℝ) (h : ∀ k < n, x ᵥ* (A ^ k * B) = 0) (k : ℕ) : x ᵥ* (A ^ k * B) = 0 := by
  obtain ⟨c, hc⟩ := pow_eq_sum_range A k
  rw [hc, Matrix.sum_mul, vecMul_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Matrix.smul_mul, vecMul_smul, h i (Finset.mem_range.mp hi), smul_zero]

/-- Helper. -/
lemma vecMul_ctrbMatrix_apply (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x : Fin n → ℝ) (p : Fin n × Fin m) :
    (x ᵥ* controllabilityMatrix A B) p = (x ᵥ* (A ^ (p.1 : ℕ) * B)) p.2 := rfl

/-- Helper: `xᵀ𝒞 = 0` iff `xᵀA^kB = 0` for every `k`. -/
lemma vecMul_ctrbMatrix_eq_zero_iff (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x : Fin n → ℝ) :
    x ᵥ* controllabilityMatrix A B = 0 ↔ ∀ k : ℕ, x ᵥ* (A ^ k * B) = 0 := by
  constructor
  · intro h
    refine vecMul_pow_of_lt A B x fun k hk => ?_
    ext j
    have := congrFun h (⟨k, hk⟩, j)
    rwa [vecMul_ctrbMatrix_apply] at this
  · intro h
    ext p
    rw [vecMul_ctrbMatrix_apply, h]
    rfl

/-- Kalman rank condition: for `T > 0`, `ẋ = Ax + Bu` is controllable on `[0, T]` iff
`rank 𝒞(A, B) = n`. With ControlLib's `isControllable_iff_controllabilityMatrix_rank_eq` this
says that `ControllableOn A B T` is ControlLib's algebraic `IsControllable A B`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 13.6. -/
@[blueprint "thm:controllableOn-iff-rank-ctrb"
  (title := "Kalman rank condition")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $T > 0$. The system $\dot x = Ax + Bu$ is controllable on $[0, T]$
    (\cref{def:controllableOn}) if and only if
    \[
    \operatorname{rank}\,\mathcal C(A, B) = \operatorname{rank}\begin{bmatrix}B & AB & \cdots &
    A^{n-1}B\end{bmatrix} = n
    \]
    (\cref{def:controllabilityMatrix}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~13.6.
  -/)
  (proof := /-- By \cref{thm:controllableOn-iff-isUnit-det}, controllability is invertibility of
    $W_c(0, T)$. If $\operatorname{rank}\,\mathcal C < n$, some $z \ne 0$ has
    $z^{\mathsf{T}} A^kB = 0$ for $k < n$, hence for all $k$ by Cayley--Hamilton, so
    $z^{\mathsf{T}} e^{At}B = 0$ for all $t$ and $z^{\mathsf{T}} W_c(0, T) = 0$. If
    $W_c(0, T)$ is singular, some $z \ne 0$ has $z^{\mathsf{T}} e^{At}B = 0$ on $[0, T]$
    (\cref{thm:gramian-mulVec-eq-zero-iff}); differentiating $k$ times at $t = 0$ gives
    $z^{\mathsf{T}} A^kB = 0$, so $z^{\mathsf{T}}\mathcal C = 0$ and
    $\operatorname{rank}\,\mathcal C < n$. -/)]
theorem controllableOn_iff_rank_ctrb (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {T : ℝ} (hT : 0 < T) :
    ControllableOn A B T ↔ (controllabilityMatrix A B).rank = n := by
  rw [controllableOn_iff_gramian_posDef A B hT, gramian_posDef_iff A B hT, rank_eq_iff_vecMul]
  simp only [vecMul_ctrbMatrix_eq_zero_iff]

/-- Controllability of `ẋ = Ax + Bu` on `[0, T]` does not depend on `T > 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 13.6. -/
@[blueprint "thm:controllableOn-iff-of-pos"
  (title := "Controllability does not depend on the horizon")
  (latexEnv := "corollary")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $T, T' > 0$. The system $\dot x = Ax + Bu$ is controllable on $[0, T]$ if and only if it is
    controllable on $[0, T']$ (\cref{def:controllableOn}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~13.6.
  -/)
  (proof := /-- Both are equivalent to $\operatorname{rank}\,\mathcal C(A, B) = n$
    (\cref{thm:controllableOn-iff-rank-ctrb}), which does not involve the horizon. -/)]
theorem controllableOn_iff_of_pos (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {T T' : ℝ} (hT : 0 < T) (hT' : 0 < T') :
    ControllableOn A B T ↔ ControllableOn A B T' := by
  rw [controllableOn_iff_gramian_posDef A B hT, controllableOn_iff_gramian_posDef A B hT',
    gramian_posDef_iff A B hT, gramian_posDef_iff A B hT']

/-- For `T > 0`, the Gramian `W_c(0, T)` and the controllability matrix `𝒞(A, B)` have the same
column space (ControlLib's `reachableSubspace A B`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 13.1. -/
@[blueprint "thm:range-gramian-eq-range-ctrb"
  (title := "The reachable subspace")
  (latexEnv := "corollary")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $T > 0$. Then
    \[
    \mathcal R\bigl(W_c(0, T)\bigr) = \mathcal R\bigl(\mathcal C(A, B)\bigr)
    \]
    (\cref{def:gramian}, \cref{def:controllabilityMatrix}, \cref{def:reachableSubspace}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~13.1.
  -/)
  (proof := /-- $\mathcal N(W_c(0, T)) = \mathcal N(\mathcal C(A, B)^{\mathsf{T}})$
    (\cref{thm:ker-gramian-eq-ker-transpose-controllabilityMatrix}). Take orthogonal
    complements: $\mathcal N(W)^\perp = \mathcal R(W)$ for the symmetric $W = W_c(0, T)$, and
    $\mathcal N(\mathcal C^{\mathsf{T}})^\perp = \mathcal R(\mathcal C)$. -/)]
theorem range_gramian_eq_range_ctrb (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {T : ℝ} (hT : 0 < T) :
    LinearMap.range (gramian A B T).mulVecLin = LinearMap.range (controllabilityMatrix A
        B).mulVecLin := by
  have hpsd := gramian_posSemidef A B hT.le
  have hWT : (gramian A B T)ᵀ = gramian A B T := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact hpsd.1
  refine range_mulVecLin_eq_of_ker _ _ fun x => ?_
  rw [hWT, ← hpsd.dotProduct_mulVec_zero_iff, star_trivial, gramian_quad_eq_zero_iff A B hT,
    mulVec_transpose, vecMul_ctrbMatrix_eq_zero_iff]
  exact ⟨fun h => vecMul_pow_eq_zero A B x hT h, fun h t _ => vecMul_expm_eq_zero A B x h t⟩

/-- A change of coordinates `x = Pz` multiplies the controllability matrix by `P⁻¹`:
`𝒞(P⁻¹AP, P⁻¹B) = P⁻¹𝒞(A, B)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 13.6. -/
@[blueprint "thm:ctrbMatrix-similarity"
  (title := "The controllability matrix under a change of coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and let
    $P \in \mathbb{R}^{n\times n}$ be invertible. Then
    \[
    \mathcal C(P^{-1}AP, P^{-1}B) = P^{-1}\mathcal C(A, B)
    \]
    (\cref{def:controllabilityMatrix}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~13.6.
  -/)
  (proof := /-- $(P^{-1}AP)^kP^{-1}B = P^{-1}A^kB$, the inner factors $PP^{-1}$ cancelling;
    compare the blocks. -/)]
theorem ctrbMatrix_similarity (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) :
    controllabilityMatrix (P⁻¹ * A * P) (P⁻¹ * B) = P⁻¹ * controllabilityMatrix A B := by
  have key : ∀ (k : ℕ) {l : ℕ} (C : Matrix (Fin n) (Fin l) ℝ),
      (P⁻¹ * A * P) ^ k * (P⁻¹ * C) = P⁻¹ * (A ^ k * C) := by
    intro k
    induction k with
    | zero => intro l C; simp
    | succ k ih =>
      intro l C
      have hstep : P⁻¹ * A * P * (P⁻¹ * C) = P⁻¹ * (A * C) := by
        rw [Matrix.mul_assoc (P⁻¹ * A) P, ← Matrix.mul_assoc P P⁻¹ C,
          Matrix.mul_nonsing_inv P hP, Matrix.one_mul, Matrix.mul_assoc]
      rw [pow_succ, Matrix.mul_assoc, hstep, ih, pow_succ, Matrix.mul_assoc]
  ext i p
  simp only [controllabilityMatrix, Matrix.of_apply, Matrix.mul_apply]
  simp only [← Matrix.mul_apply]
  rw [key]

/-- Helper: for `T > 0`, controllable iff no `x ≠ 0` has `xᵀA^kB = 0` for all `k`. -/
lemma controllableOn_iff_vecMul (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {T : ℝ} (hT : 0 < T) :
    ControllableOn A B T ↔ ∀ x : Fin n → ℝ, (∀ k : ℕ, x ᵥ* (A ^ k * B) = 0) → x = 0 :=
  (controllableOn_iff_gramian_posDef A B hT).trans (gramian_posDef_iff A B hT)

/-- `l13:thm:pbheig` — NOT controllable iff some nonzero left
eigenvector `η` of `A` (over `ℂ`) satisfies `ηᵀB = 0`. -/
private theorem not_controllableOn_iff_exists_left_eigvec (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {T : ℝ} (hT : 0 < T) :
    ¬ ControllableOn A B T ↔
      ∃ (η : Fin n → ℂ) (μ : ℂ), η ≠ 0 ∧ η ᵥ* complexify A = μ • η ∧ η ᵥ* complexify B = 0 := by
  rw [controllableOn_iff_vecMul A B hT]
  constructor
  · intro hnc
    push Not at hnc
    obtain ⟨x, hx, hx0⟩ := hnc
    let f : Module.End ℂ (Fin n → ℂ) := (complexify A)ᵀ.mulVecLin
    let V : Submodule ℂ (Fin n → ℂ) := ⨅ k : ℕ, LinearMap.ker ((complexify A ^ k * complexify
        B)ᵀ.mulVecLin)
    have hmemV : ∀ η, η ∈ V ↔ ∀ k : ℕ, η ᵥ* (complexify A ^ k * complexify B) = 0 := by
      intro η
      simp only [V, Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply, mulVec_transpose]
    have hinv : ∀ η ∈ V, f η ∈ V := by
      intro η hη
      rw [hmemV] at hη ⊢
      intro k
      simp only [f, mulVecLin_apply, mulVec_transpose, vecMul_vecMul]
      rw [← Matrix.mul_assoc, ← pow_succ']
      exact hη (k + 1)
    have hxV : (fun i => (x i : ℂ)) ∈ V := by
      rw [hmemV]
      intro k
      rw [← complexify_pow, ← complexify_mul, ofReal_vecMul_toℂ, hx k]
      ext j; simp
    have hxne : (fun i => (x i : ℂ)) ≠ 0 := by
      intro h; apply hx0; ext i
      have := congrFun h i
      simpa using this
    have : Nontrivial V := ⟨⟨⟨_, hxV⟩, 0, fun h => hxne (congrArg Subtype.val h)⟩⟩
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (f.restrict hinv)
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    refine ⟨v, μ, fun h => hv.2 (Subtype.ext h), ?_, ?_⟩
    · have := congrArg Subtype.val hv.apply_eq_smul
      simpa [f, LinearMap.restrict_apply, mulVec_transpose] using this
    · have := (hmemV v).mp v.2 0
      simpa using this
  · rintro ⟨η, μ, hη, hA, hB⟩ hctrl
    have hpow : ∀ k : ℕ, η ᵥ* complexify (A ^ k * B) = 0 := by
      intro k
      rw [complexify_mul, complexify_pow, ← vecMul_vecMul, vecMul_pow_of_eigen hA, smul_vecMul, hB,
          smul_zero]
    have hre := hctrl (fun i => (η i).re) fun k => by
      rw [← re_vecMul_toℂ, hpow k]; ext; simp
    have him := hctrl (fun i => (η i).im) fun k => by
      rw [← im_vecMul_toℂ, hpow k]; ext; simp
    apply hη
    ext i
    apply Complex.ext
    · simpa using congrFun hre i
    · simpa using congrFun him i

/-- Helper: `rank [μI − A, B] = n` iff no `η ≠ 0` has `ηᵀA = μηᵀ` and `ηᵀB = 0`. -/
lemma rank_pbh_iff (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (μ : ℂ) :
    (Matrix.fromCols (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify B)).rank = n ↔
      ∀ η : Fin n → ℂ, η ᵥ* complexify A = μ • η → η ᵥ* complexify B = 0 → η = 0 := by
  rw [rank_eq_iff_vecMul]
  refine forall_congr' fun η => ?_
  have hsplit : η ᵥ* Matrix.fromCols (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A)
      (complexify B) = 0 ↔
      η ᵥ* complexify A = μ • η ∧ η ᵥ* complexify B = 0 := by
    have h1 : η ᵥ* (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) = μ • η - η ᵥ* complexify A
        := by
      rw [vecMul_sub, vecMul_smul, vecMul_one]
    constructor
    · intro h
      have hl : η ᵥ* (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) = 0 := by
        ext j; have := congrFun h (Sum.inl j); simpa [vecMul, dotProduct] using this
      have hr : η ᵥ* complexify B = 0 := by
        ext j; have := congrFun h (Sum.inr j); simpa [vecMul, dotProduct] using this
      rw [h1, sub_eq_zero] at hl
      exact ⟨hl.symm, hr⟩
    · rintro ⟨hA, hB⟩
      have hl : η ᵥ* (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) = 0 := by
        rw [h1, hA, sub_self]
      ext (j | j)
      · have := congrFun hl j; simpa [vecMul, dotProduct] using this
      · have := congrFun hB j; simpa [vecMul, dotProduct] using this
  rw [hsplit]
  exact ⟨fun h hA hB => h ⟨hA, hB⟩, fun h ⟨hA, hB⟩ => h hA hB⟩

/-- PBH rank test at the eigenvalues: for `T > 0`, `ẋ = Ax + Bu` is controllable on `[0, T]` iff
`rank [λI - A, B] = n` for every eigenvalue `λ ∈ σ(A)` (over `ℂ`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 13.8. -/
@[blueprint "thm:controllableOn-iff-pbh-rank"
  (title := "PBH rank test at the eigenvalues")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$, read as
    complex matrices (\cref{def:matrix-complexify}), and $T > 0$. The system
    $\dot x = Ax + Bu$ is controllable on $[0, T]$ (\cref{def:controllableOn}) if and only if
    \[
    \operatorname{rank}\begin{bmatrix}\lambda I - A & B\end{bmatrix} = n
    \qquad \text{for every } \lambda \in \sigma(A) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~13.8.
  -/)
  (proof := /-- $\operatorname{rank}[\lambda I - A\ \ B] < n$ if and only if some
    $\eta \ne 0$ has $\eta^{\mathsf{T}}[\lambda I - A\ \ B] = 0$, that is,
    $\eta^{\mathsf{T}} A = \lambda\eta^{\mathsf{T}}$ and $\eta^{\mathsf{T}} B = 0$; such an
    $\eta$ forces $\lambda \in \sigma(A)$. Conclude with
    \cref{thm:not-controllableOn-iff-exists-left-eigenvector}. -/)]
theorem controllableOn_iff_pbh_rank (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {T : ℝ} (hT : 0 < T) :
    ControllableOn A B T ↔
      ∀ μ ∈ spectrum ℂ (complexify A),
        (Matrix.fromCols (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify B)).rank =
            n := by
  constructor
  · intro hc μ _
    rw [rank_pbh_iff]
    intro η hA hB
    by_contra hη
    exact (not_controllableOn_iff_exists_left_eigvec A B hT).mpr ⟨η, μ, hη, hA, hB⟩ hc
  · intro H
    by_contra hnc
    obtain ⟨η, μ, hη, hA, hB⟩ := (not_controllableOn_iff_exists_left_eigvec A B hT).mp hnc
    exact hη ((rank_pbh_iff A B μ).mp (H μ (mem_spectrum_of_left_eigvec hη hA)) η hA hB)

/-- Helper: Lyapunov uniqueness: if `A` is Hurwitz and `AX + XAᵀ = 0` then `X = 0`. -/
lemma lyap_homog_eq_zero (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsHurwitz A)
    (X : Matrix (Fin n) (Fin n) ℝ) (hX : A * X + X * Aᵀ = 0) : X = 0 := by
  have hd : ∀ t, HasDerivAt (fun s => NormedSpace.exp ((s : ℝ) • A) * X * (NormedSpace.exp ((s : ℝ)
      • A))ᵀ) 0 t := by
    intro t
    have := hasDerivAt_conj A X t
    rwa [hX, Matrix.mul_zero, Matrix.zero_mul] at this
  have hconst : ∀ t, NormedSpace.exp ((t : ℝ) • A) * X * (NormedSpace.exp ((t : ℝ) • A))ᵀ = X := by
    intro t
    have := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
      (fun s => (hd s).deriv) t 0
    rw [this, expm_zero, transpose_one, Matrix.one_mul, Matrix.mul_one]
  ext i j
  have ht := tendsto_conj A hA X i j
  simp only [hconst] at ht
  exact tendsto_nhds_unique tendsto_const_nhds ht

/-- Helper (gramianInf_eq). -/
lemma gramianInf_eq (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (k l : Fin n) :
    gramianInf A B k l = ∫ t in Set.Ioi 0, (NormedSpace.exp ((t : ℝ) • A) * (B * Bᵀ) *
        (NormedSpace.exp ((t : ℝ) • A))ᵀ) k l := by
  simp only [gramianInf, of_apply, Matrix.mul_assoc]

/-- Helper (lyap_gramianInf). -/
lemma lyap_gramianInf (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (hA : IsHurwitz A) : A * gramianInf A B + gramianInf A B * Aᵀ = -(B * Bᵀ) := by
  set Y := B * Bᵀ
  set C : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t => NormedSpace.exp ((t : ℝ) • A) * Y *
      (NormedSpace.exp ((t : ℝ) • A))ᵀ with hC
  have hint := integrableOn_conj A hA Y
  have hcomm : ∀ t, A * C t + C t * Aᵀ = NormedSpace.exp ((t : ℝ) • A) * (A * Y + Y * Aᵀ) *
      (NormedSpace.exp ((t : ℝ) • A))ᵀ := by
    intro t
    have h1 := expm_commute A t
    have h2 : Aᵀ * (NormedSpace.exp ((t : ℝ) • A))ᵀ = (NormedSpace.exp ((t : ℝ) • A))ᵀ * Aᵀ := by
      rw [← transpose_mul, ← transpose_mul, h1]
    simp only [hC, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc A, h1, h2, Matrix.mul_assoc]
  have hint' : ∀ k l, IntegrableOn (fun t => C t k l) (Set.Ioi 0) := hint
  have hW' : ∀ k l, gramianInf A B k l = ∫ t in Set.Ioi 0, C t k l := gramianInf_eq A B
  set W := gramianInf A B
  ext i j
  have hLHS : (A * W + W * Aᵀ) i j = ∫ t in Set.Ioi 0, (A * C t + C t * Aᵀ) i j := by
    simp only [Matrix.add_apply, Matrix.mul_apply, hW']
    rw [integral_add (integrable_finsetSum _ fun k _ => (hint' k j).const_mul _)
      (integrable_finsetSum _ fun k _ => (hint' i k).mul_const _),
      integral_finsetSum _ fun k _ => (hint' k j).const_mul _,
      integral_finsetSum _ fun k _ => (hint' i k).mul_const _]
    simp only [MeasureTheory.integral_const_mul, MeasureTheory.integral_mul_const]
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun s => C s i j)
      ((A * C t + C t * Aᵀ) i j) t := by
    intro t _
    rw [hcomm]
    exact (entryCLM i j).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_conj A Y t)
  have hf'int : IntegrableOn (fun t => (A * C t + C t * Aᵀ) i j) (Set.Ioi 0) := by
    simp only [Matrix.add_apply, Matrix.mul_apply]
    exact (integrable_finsetSum _ fun k _ => (hint' k j).const_mul _).add
      (integrable_finsetSum _ fun k _ => (hint' i k).mul_const _)
  have hcont : ContinuousWithinAt (fun s => C s i j) (Set.Ici 0) 0 :=
    ((continuous_conj A Y).matrix_elem i j).continuousWithinAt
  have := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hf'int (tendsto_conj A hA Y i j)
  rw [hLHS, this]
  simp [hC, Y]

/-- Helper (gramianInf_unique). -/
private lemma gramianInf_unique (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (hA : IsHurwitz A) (W : Matrix (Fin n) (Fin n) ℝ) (hW : A * W + W * Aᵀ = -(B * Bᵀ)) :
    W = gramianInf A B := by
  have h := lyap_gramianInf A B hA
  have := lyap_homog_eq_zero A hA (W - gramianInf A B) (by
    rw [Matrix.mul_sub, Matrix.sub_mul, sub_add_sub_comm, hW, h, sub_self])
  exact sub_eq_zero.mp this

/-- Helper (gramianInf_quad). -/
lemma gramianInf_quad (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (hA : IsHurwitz A) (x : Fin n → ℝ) :
    IntegrableOn (fun t => (x ᵥ* (NormedSpace.exp ((t : ℝ) • A) * B)) ⬝ᵥ (x ᵥ* (NormedSpace.exp ((t
        : ℝ) • A) * B))) (Set.Ioi 0) ∧
    x ⬝ᵥ (gramianInf A B *ᵥ x) =
      ∫ t in Set.Ioi 0, (x ᵥ* (NormedSpace.exp ((t : ℝ) • A) * B)) ⬝ᵥ (x ᵥ* (NormedSpace.exp ((t :
          ℝ) • A) * B)) := by
  set f : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t => NormedSpace.exp ((t : ℝ) • A) * B * Bᵀ *
      (NormedSpace.exp ((t : ℝ) • A))ᵀ with hf
  have hint : ∀ i j, IntegrableOn (fun t => f t i j) (Set.Ioi 0) := by
    intro i j
    have := integrableOn_conj A hA (B * Bᵀ) i j
    simpa only [hf, Matrix.mul_assoc] using this
  have hpt : ∀ t, x ⬝ᵥ (f t *ᵥ x) = (x ᵥ* (NormedSpace.exp ((t : ℝ) • A) * B)) ⬝ᵥ (x ᵥ*
      (NormedSpace.exp ((t : ℝ) • A) * B)) := by
    intro t
    have : f t = (NormedSpace.exp ((t : ℝ) • A) * B) * (NormedSpace.exp ((t : ℝ) • A) * B)ᵀ := by
      simp only [hf, transpose_mul, Matrix.mul_assoc]
    rw [this, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, mulVec_transpose]
  have hgi : IntegrableOn (fun t => x ⬝ᵥ (f t *ᵥ x)) (Set.Ioi 0) := by
    simp only [dotProduct, mulVec]
    refine integrable_finsetSum _ fun i _ => ?_
    have h := integrable_finsetSum Finset.univ fun j _ => (hint i j).mul_const (x j)
    simpa only [Finset.sum_fn] using h.const_mul (x i)
  have hq : x ⬝ᵥ (gramianInf A B *ᵥ x) = ∫ t in Set.Ioi 0, x ⬝ᵥ (f t *ᵥ x) := by
    simp only [dotProduct, mulVec, gramianInf, of_apply]
    rw [MeasureTheory.integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum]
      · simp only [MeasureTheory.integral_mul_const]; rfl
      · exact fun j _ => (hint i j).mul_const _
    · intro i _
      have h := integrable_finsetSum Finset.univ fun j _ => (hint i j).mul_const (x j)
      simpa only [Finset.sum_fn] using h.const_mul (x i)
  simp only [hpt] at hgi hq
  exact ⟨hgi, hq⟩

/-- Helper (gramianInf_transpose). -/
lemma gramianInf_transpose (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    (gramianInf A B)ᵀ = gramianInf A B := by
  ext i j
  simp only [transpose_apply, gramianInf, of_apply]
  congr 1; ext t
  rw [← transpose_apply (NormedSpace.exp ((t : ℝ) • A) * B * Bᵀ * (NormedSpace.exp ((t : ℝ) • A))ᵀ)
      i j]
  simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]

/-- Helper (gramianInf_posDef_iff). -/
private lemma gramianInf_posDef_iff (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (hA : IsHurwitz A) :
    (gramianInf A B).PosDef ↔ ∀ T, 0 < T → ControllableOn A B T := by
  have hH : (gramianInf A B).IsHermitian := by
    simp [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, gramianInf_transpose]
  constructor
  · intro hW T hT
    rw [controllableOn_iff_vecMul A B hT]
    intro x hx
    by_contra hne
    have hpos := hW.dotProduct_mulVec_pos hne
    rw [star_trivial, (gramianInf_quad A B hA x).2] at hpos
    simp [vecMul_expm_eq_zero A B x hx] at hpos
  · intro H
    have h1 := (controllableOn_iff_gramian_posDef A B one_pos).mp (H 1 one_pos)
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun x hx => ?_
    have hp := h1.dotProduct_mulVec_pos hx
    rw [star_trivial, gramian_quad, intervalIntegral.integral_of_le zero_le_one] at hp
    rw [star_trivial, (gramianInf_quad A B hA x).2]
    refine lt_of_lt_of_le hp (setIntegral_mono_set (gramianInf_quad A B hA x).1 ?_
      Set.Ioc_subset_Ioi_self.eventuallySubset)
    exact (ae_restrict_iff' measurableSet_Ioi).mpr
      (Filter.Eventually.of_forall fun t _ => Fintype.sum_nonneg fun i => mul_self_nonneg _)

/-- `l13:thm:infinite` — if `A` is Hurwitz, `W_{c,∞}` exists (the integrals
converge), is the unique solution of `AW + WAᵀ = −BBᵀ`, and is positive definite
iff the system is controllable. -/
private theorem gramianInf_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (hA : IsHurwitz A) :
    (∀ i j, IntegrableOn (fun t => (NormedSpace.exp ((t : ℝ) • A) * B * Bᵀ * (NormedSpace.exp ((t :
        ℝ) • A))ᵀ) i j) (Set.Ioi 0)) ∧
    A * gramianInf A B + gramianInf A B * Aᵀ = -(B * Bᵀ) ∧
    (∀ W, A * W + W * Aᵀ = -(B * Bᵀ) → W = gramianInf A B) ∧
    ((gramianInf A B).PosDef ↔ ∀ T, 0 < T → ControllableOn A B T) := by
  refine ⟨fun i j => ?_, lyap_gramianInf A B hA, gramianInf_unique A B hA,
    gramianInf_posDef_iff A B hA⟩
  simpa only [Matrix.mul_assoc] using integrableOn_conj A hA (B * Bᵀ) i j

/-- Helper: `𝒞_N v = ∑_k A^k B v_k`. -/
lemma ctrbMatrixN_mulVec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (N : ℕ)
    (v : Fin N × Fin m → ℝ) :
    ctrbMatrixN A B N *ᵥ v = ∑ k : Fin N, (A ^ (k : ℕ) * B) *ᵥ fun j => v (k, j) := by
  ext i
  simp only [ctrbMatrixN, mulVec, dotProduct, of_apply, Finset.sum_apply,
    Fintype.sum_prod_type]

/-- Helper: reversing the time index in the input sum. -/
lemma sum_rev_pow (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (N : ℕ)
    (w : Fin N → Fin m → ℝ) :
    ∑ k : Fin N, (A ^ (N - 1 - (k : ℕ)) * B) *ᵥ w k =
      ∑ k : Fin N, (A ^ (k : ℕ) * B) *ᵥ w k.rev := by
  rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Fin.revPerm_apply, Fin.val_rev]
  congr 3; have := k.isLt; omega

/-- The discrete-time system `x(t+1) = Ax(t) + Bu(t)` is controllable in `N` steps (every `x(0)`
can be carried to every `x(N)`, with `dtState` the state after `N` steps) if and only if the
`N`-step controllability matrix `𝒞_N` has rank `n`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 13.11. -/
@[blueprint "thm:dt-reachable-iff"
  (title := "Discrete time: controllable in N steps iff rank C_N = n")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $N \in \mathbb{N}$. The system $x(t+1) = Ax(t) + Bu(t)$ is controllable in $N$ steps, that
    is, for all $x_0, x_1 \in \mathbb{R}^n$ there is an input sequence $u(0), u(1), \dots$ whose
    solution with $x(0) = x_0$ has $x(N) = x_1$, if and only if
    $\operatorname{rank}\,\mathcal{C}_N = n$, where $\mathcal{C}_N$ is the $N$-step
    controllability matrix (\cref{def:ctrbMatrixN}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~13.11.
  -/)
  (proof := /-- By the response formula,
    $x(N) = A^Nx(0) + \sum_{k<N} A^{N-1-k}Bu(k) = A^Nx(0) + \mathcal{C}_N v$, where $v$ stacks
    $u(N-1), \dots, u(0)$. If the system is controllable in $N$ steps, taking $x(0) = 0$ shows
    that $\mathcal{C}_N$ is onto, i.e.\ has rank $n$. Conversely, if $\mathcal{C}_N$ is onto,
    choose $v$ with $\mathcal{C}_N v = x_1 - A^Nx_0$ and read the inputs off $v$. -/)]
theorem dt_reachable_iff (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (N : ℕ) :
    (∀ x₀ x₁ : Fin n → ℝ, ∃ u, dtState A B x₀ u N = x₁) ↔ (ctrbMatrixN A B N).rank = n := by
  rw [rank_eq_iff_surj]
  constructor
  · intro h y
    obtain ⟨u, hu⟩ := h 0 y
    rw [dtState_eq, mulVec_zero, zero_add,
      sum_rev_pow A B N (fun k => u k)] at hu
    exact ⟨fun p => u p.1.rev p.2, by rw [ctrbMatrixN_mulVec, ← hu]⟩
  · intro h x₀ x₁
    obtain ⟨v, hv⟩ := h (x₁ - A ^ N *ᵥ x₀)
    refine ⟨fun k j => if hk : k < N then v (Fin.rev ⟨k, hk⟩, j) else 0, ?_⟩
    rw [dtState_eq,
      sum_rev_pow A B N (fun k j => if hk : (k : ℕ) < N then v (Fin.rev ⟨k, hk⟩, j) else 0)]
    simp only [Fin.is_lt, dite_true, Fin.eta, Fin.rev_rev]
    rw [← ctrbMatrixN_mulVec, hv, add_sub_cancel]

/-- `l13:thm:dt` (part: rank 𝒞 = n, and then n steps suffice) — if every state
is reachable in some number of steps,
then `n` steps suffice, and this happens iff `rank 𝒞(A,B) = n`. -/
private theorem dt_reachable_iff_rank_ctrb (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    ((∃ N, ∀ x₀ x₁ : Fin n → ℝ, ∃ u, dtState A B x₀ u N = x₁) ↔ (controllabilityMatrix A B).rank =
        n) ∧
      ((controllabilityMatrix A B).rank = n → ∀ x₀ x₁ : Fin n → ℝ, ∃ u, dtState A B x₀ u n = x₁) :=
          by
  have hn : (controllabilityMatrix A B).rank = n → ∀ x₀ x₁ : Fin n → ℝ, ∃ u, dtState A B x₀ u n =
      x₁ :=
    fun h => (dt_reachable_iff A B n).mpr h
  refine ⟨⟨fun ⟨N, hN⟩ => ?_, fun h => ⟨n, hn h⟩⟩, hn⟩
  rw [dt_reachable_iff, rank_eq_iff_surj] at hN
  rw [rank_eq_iff_surj]
  intro y
  obtain ⟨v, hv⟩ := hN y
  rw [ctrbMatrixN_mulVec] at hv
  have : y ∈ LinearMap.range (controllabilityMatrix A B).mulVecLin := by
    rw [← hv]
    exact Submodule.sum_mem _ fun k _ => pow_mul_mulVec_mem_range A B k _
  obtain ⟨w, hw⟩ := this
  exact ⟨w, hw⟩

/-- Helper: `𝓛_r u = ∫₀ᵀ (e^{A(T-τ)}B) u(τ) dτ`. -/
lemma reachOp_eq (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (T : ℝ)
    (u : ℝ → Fin m → ℝ) :
    reachOp A B T u = ∫ τ in (0)..T, (NormedSpace.exp (((T - τ) : ℝ) • A) * B) *ᵥ u τ := by
  simp only [reachOp, mulVec_mulVec]

/-- Helper: the integrand of `𝓛_r u` is integrable for admissible `u`. -/
lemma reachOp_integrable (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) {T : ℝ}
    (hT : 0 ≤ T) {u : ℝ → Fin m → ℝ} (hu : Admissible T u) :
    IntervalIntegrable (fun τ => (NormedSpace.exp (((T - τ) : ℝ) • A) * B) *ᵥ u τ) volume 0 T :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
    (integrableOn_mulVec (continuous_expm_shift_mul A B T) (admissible_integrableOn hu))

/-- Helper: `x(T) = e^{AT}x(0) + 𝓛_r u`. -/
lemma finalState_eq_reachOp (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (T : ℝ) (x₀ : Fin n → ℝ) (u : ℝ → Fin m → ℝ) :
    finalState A B T x₀ u = NormedSpace.exp ((T : ℝ) • A) *ᵥ x₀ + reachOp A B T u := rfl

/-- Helper: the shifted form of the Gramian (the proof of `gramian_eq_shifted`). -/
lemma gramian_eq_shifted_aux (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (T : ℝ) :
    gramian A B T =
      Matrix.of fun i j => ∫ τ in (0)..T, (NormedSpace.exp (((T - τ) : ℝ) • A) * B * Bᵀ *
          (NormedSpace.exp (((T - τ) : ℝ) • A))ᵀ) i j := by
  ext i j
  have := intervalIntegral.integral_comp_sub_left
    (fun s => (NormedSpace.exp ((s : ℝ) • A) * B * Bᵀ * (NormedSpace.exp ((s : ℝ) • A))ᵀ) i j) (a
        := 0) (b := T) T
  simp only [sub_self, sub_zero] at this
  simp only [gramian, of_apply, this]

/-- Helper: `𝓛_r^* z` is continuous. -/
lemma continuous_reachAdj (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (T : ℝ) (z : Fin n → ℝ) : Continuous (reachAdj A B T z) := by
  have hE : Continuous fun t => (NormedSpace.exp (((T - t) : ℝ) • A))ᵀ :=
    ((continuous_expm A).comp (continuous_const.sub continuous_id)).matrix_transpose
  exact continuous_const.matrix_mulVec (hE.matrix_mulVec continuous_const)

/-- Helper: `(𝓛_r^* z)(t) = zᵀe^{A(T-t)}B`. -/
lemma reachAdj_eq (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (T : ℝ) (z : Fin n → ℝ) (t : ℝ) : reachAdj A B T z t = z ᵥ* (NormedSpace.exp (((T - t) : ℝ) •
        A) * B) := by
  rw [reachAdj, mulVec_mulVec, ← transpose_mul, mulVec_transpose]

/-- Helper: `⟨𝓛_r u, z⟩ = ⟨u, 𝓛_r^* z⟩` for admissible `u`. -/
lemma reachOp_dot (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {T : ℝ} (hT : 0 ≤ T) {u : ℝ → Fin m → ℝ} (hu : Admissible T u) (z : Fin n → ℝ) :
    reachOp A B T u ⬝ᵥ z = ∫ t in (0)..T, u t ⬝ᵥ reachAdj A B T z t := by
  let L : (Fin n → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun v => z ⬝ᵥ v
      map_add' := dotProduct_add z
      map_smul' := fun c v => dotProduct_smul c z v }
  rw [dotProduct_comm, reachOp_eq]
  rw [← show (∫ τ in (0)..T, z ⬝ᵥ ((NormedSpace.exp (((T - τ) : ℝ) • A) * B) *ᵥ u τ)) =
      z ⬝ᵥ ∫ τ in (0)..T, (NormedSpace.exp (((T - τ) : ℝ) • A) * B) *ᵥ u τ from
    L.intervalIntegral_comp_comm (reachOp_integrable A B hT hu)]
  congr 1; ext t
  rw [reachAdj_eq, dotProduct_mulVec, dotProduct_comm]

/-- Helper: `𝓛_r 𝓛_r^* z = W_c(0, T) z`. -/
lemma reachOp_reachAdj (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (T : ℝ) (z : Fin n → ℝ) :
    reachOp A B T (reachAdj A B T z) = gramian A B T *ᵥ z := by
  rw [gramian_eq_shifted_aux, matrix_intervalIntegral_mulVec]
  · simp only [reachOp, reachAdj, mulVec_mulVec, Matrix.mul_assoc]
  · exact (((continuous_expm_shift_mul A B T).matrix_mul continuous_const).matrix_mul
      ((continuous_expm A).comp (continuous_const.sub continuous_id)).matrix_transpose)

/-- Helper: a vector orthogonal to `𝒩(Mᵀ)` lies in `𝓡(M)`. -/
lemma mem_range_of_orth_ker {ι : Type} [Fintype ι] (M : Matrix (Fin n) ι ℝ)
    (x : Fin n → ℝ) (h : ∀ z, Mᵀ *ᵥ z = 0 → x ⬝ᵥ z = 0) :
    x ∈ LinearMap.range M.mulVecLin := by
  classical
  have key : LinearMap.range (toEuclideanLin M) = (LinearMap.ker (toEuclideanLin Mᴴ))ᗮ := by
    rw [toEuclideanLin_conjTranspose_eq_adjoint, ← LinearMap.orthogonal_range,
      Submodule.orthogonal_orthogonal]
  have hx : WithLp.toLp 2 x ∈ LinearMap.range (toEuclideanLin M) := by
    rw [key, Submodule.mem_orthogonal]
    intro u hu
    rw [LinearMap.mem_ker] at hu
    have hu' : Mᵀ *ᵥ WithLp.ofLp u = 0 := by
      have := congrArg WithLp.ofLp hu
      simpa [toLpLin_apply, conjTranspose_eq_transpose_of_trivial] using this
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simpa [star_trivial] using h _ hu'
  obtain ⟨v, hv⟩ := hx
  refine ⟨WithLp.ofLp v, ?_⟩
  have := congrArg WithLp.ofLp hv
  simpa [toLpLin_apply] using this

/-- Helper: `W_c(0, T)` is symmetric (every `T`). -/
lemma gramian_transpose (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (T : ℝ) :
    (gramian A B T)ᵀ = gramian A B T := by
  ext i j
  simp only [transpose_apply, gramian, of_apply]
  congr 1; ext t
  rw [← transpose_apply (NormedSpace.exp ((t : ℝ) • A) * B * Bᵀ * (NormedSpace.exp ((t : ℝ) • A))ᵀ)
      i j]
  simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]

/-- For `T > 0`, `W_c(0, T)z = 0` iff `zᵀe^{At}B = 0` for every `t ∈ [0, T]`: the null space of
the Gramian.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 13.2. -/
@[blueprint "thm:gramian-mulVec-eq-zero-iff"
  (title := "Gramian test: the null space")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$, $T > 0$
    and $z \in \mathbb{R}^n$. Then $W_c(0, T)z = 0$ (\cref{def:gramian}) if and only if
    \[
    z^{\mathsf{T}} e^{At}B = 0 \qquad \text{for every } t \in [0, T] .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~13.2.
  -/)
  (proof := /-- $W_c(0, T)$ is positive semidefinite (\cref{thm:gramian-posSemidef}), so
    $W_c(0, T)z = 0$ if and only if
    $z^{\mathsf{T}} W_c(0, T)z = \int_0^T \lVert z^{\mathsf{T}} e^{At}B\rVert_2^2\,dt = 0$. The
    integrand is continuous and nonnegative, so the integral vanishes if and only if the
    integrand vanishes on $[0, T]$. -/)]
lemma gramian_mulVec_eq_zero_iff (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {T : ℝ} (hT : 0 < T) (z : Fin n → ℝ) :
    gramian A B T *ᵥ z = 0 ↔ ∀ t ∈ Set.Icc 0 T, z ᵥ* (NormedSpace.exp ((t : ℝ) • A) * B) = 0 := by
  rw [← (gramian_posSemidef A B hT.le).dotProduct_mulVec_zero_iff, star_trivial,
    gramian_quad_eq_zero_iff A B hT]

/-- For `T > 0`, the set of states `𝓛_r u` reached from the origin by admissible inputs is the
column space `𝓡(W_c(0, T))` of the Gramian.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 13.2. -/
@[blueprint "thm:reachOp-image-eq"
  (title := "Gramian test: the reachable set")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $T > 0$, and let $\mathcal L_r$ be the reachability operator (\cref{def:reachOp}). Then
    \[
    \{\, \mathcal L_r u : u \text{ admissible} \,\} = \mathcal R\bigl(W_c(0, T)\bigr)
    \]
    (\cref{def:admissible}, \cref{def:gramian}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~13.2.
  -/)
  (proof := /-- For $x = W_c(0, T)z$, the input $u(t) = B^{\mathsf{T}} e^{A^{\mathsf{T}}(T-t)}z$
    is continuous, hence admissible, and $\mathcal L_r u = W_c(0, T)z$ (substitute
    $t = T - \tau$). Conversely $\mathcal R(W_c(0, T)) = \mathcal N(W_c(0, T))^\perp$, the
    Gramian being symmetric. If $W_c(0, T)z = 0$ then $z^{\mathsf{T}} e^{At}B = 0$ on $[0, T]$
    (\cref{thm:gramian-mulVec-eq-zero-iff}), so
    $z^{\mathsf{T}}\mathcal L_r u = \int_0^T z^{\mathsf{T}} e^{A(T-\tau)}Bu(\tau)\,d\tau = 0$:
    $\mathcal L_r u \in \mathcal N(W_c(0, T))^\perp$. -/)]
lemma reachOp_image_eq (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {T : ℝ} (hT : 0 < T) :
    {x : Fin n → ℝ | ∃ u, Admissible T u ∧ reachOp A B T u = x} =
      (LinearMap.range (gramian A B T).mulVecLin : Set (Fin n → ℝ)) := by
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine mem_range_of_orth_ker _ _ fun z hz => ?_
    rw [gramian_transpose, gramian_mulVec_eq_zero_iff A B hT] at hz
    rw [reachOp_dot A B hT.le hu, intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)),
      intervalIntegral.integral_zero]
    intro t ht
    rw [Set.uIcc_of_le hT.le] at ht
    simp only [reachAdj_eq, hz (T - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩, dotProduct_zero]
  · rintro ⟨z, rfl⟩
    exact ⟨reachAdj A B T z, admissible_of_continuous (continuous_reachAdj A B T z) T,
      reachOp_reachAdj A B T z⟩

/-- For `T > 0`, `ẋ = Ax + Bu` is controllable on `[0, T]` iff the Gramian `W_c(0, T)` is
invertible.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 13.2. -/
@[blueprint "thm:controllableOn-iff-isUnit-det"
  (title := "Gramian test: invertibility")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $T > 0$. The system $\dot x = Ax + Bu$ is controllable on $[0, T]$
    (\cref{def:controllableOn}) if and only if $W_c(0, T)$ (\cref{def:gramian}) is invertible,
    $\det W_c(0, T) \ne 0$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~13.2.
  -/)
  (proof := /-- $W_c(0, T)$ is positive semidefinite (\cref{thm:gramian-posSemidef}), and a
    positive semidefinite matrix is positive definite if and only if it is invertible. Conclude
    with \cref{thm:controllableOn-iff-gramian-posDef}. -/)]
lemma controllableOn_iff_isUnit_det (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {T : ℝ} (hT : 0 < T) :
    ControllableOn A B T ↔ IsUnit (gramian A B T).det := by
  constructor
  · intro hc
    exact isUnit_iff_ne_zero.mpr ((controllableOn_iff_gramian_posDef A B hT).mp hc).det_pos.ne'
  · intro hW x₀ x₁
    exact ⟨_, admissible_of_continuous (continuous_minEnergyInput A B T _) T,
      finalState_steer A B T hW x₀ x₁⟩

/-- Helper: the integrand `e^{At}BBᵀe^{Aᵀt}` of the Gramian is continuous. -/
lemma continuous_gramian_integrand (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    Continuous fun t => NormedSpace.exp ((t : ℝ) • A) * B * Bᵀ * (NormedSpace.exp ((t : ℝ) • A))ᵀ :=
  ((((continuous_expm A).matrix_mul continuous_const).matrix_mul continuous_const).matrix_mul
    (continuous_expm A).matrix_transpose)

/-- Helper: `d/dt (e^{At}BBᵀe^{Aᵀt}) = A(e^{At}BBᵀe^{Aᵀt}) + (e^{At}BBᵀe^{Aᵀt})Aᵀ`. -/
lemma hasDerivAt_gramian_integrand (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (t : ℝ) :
    HasDerivAt (fun s => NormedSpace.exp ((s : ℝ) • A) * B * Bᵀ * (NormedSpace.exp ((s : ℝ) • A))ᵀ)
      (A * (NormedSpace.exp ((t : ℝ) • A) * B * Bᵀ * (NormedSpace.exp ((t : ℝ) • A))ᵀ) +
          (NormedSpace.exp ((t : ℝ) • A) * B * Bᵀ * (NormedSpace.exp ((t : ℝ) • A))ᵀ) * Aᵀ) t := by
  have h := hasDerivAt_conj A (B * Bᵀ) t
  have h1 := expm_commute A t
  have h2 : Aᵀ * (NormedSpace.exp ((t : ℝ) • A))ᵀ = (NormedSpace.exp ((t : ℝ) • A))ᵀ * Aᵀ := by
    rw [← transpose_mul, ← transpose_mul, h1]
  convert h using 1
  · ext s; simp only [Matrix.mul_assoc]
  · simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc A, h1, h2, Matrix.mul_assoc]

/-- Helper: `∫ (AC + CAᵀ) = A(∫C) + (∫C)Aᵀ`, entrywise, for continuous `C`. -/
lemma intervalIntegral_lyap (A : Matrix (Fin n) (Fin n) ℝ) (C : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hC : Continuous C) (a b : ℝ) (i j : Fin n) :
    ∫ t in a..b, (A * C t + C t * Aᵀ) i j =
      (A * Matrix.of (fun k l => ∫ t in a..b, C t k l) +
        Matrix.of (fun k l => ∫ t in a..b, C t k l) * Aᵀ) i j := by
  have hCi : ∀ k l, IntervalIntegrable (fun t => C t k l) volume a b :=
    fun k l => (hC.matrix_elem k l).intervalIntegrable a b
  simp only [Matrix.add_apply, Matrix.mul_apply, of_apply]
  rw [intervalIntegral.integral_add
      ((IntervalIntegrable.sum Finset.univ fun k _ => (hCi k j).const_mul (A i k)).congr
        (fun t _ => by simp [Finset.sum_apply]))
      ((IntervalIntegrable.sum Finset.univ fun k _ => (hCi i k).mul_const (Aᵀ k j)).congr
        (fun t _ => by simp [Finset.sum_apply])),
    intervalIntegral.integral_finsetSum fun k _ => (hCi k j).const_mul _,
    intervalIntegral.integral_finsetSum fun k _ => (hCi i k).mul_const _]
  simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]

/-- Helper: the final state in the coordinates `z = P⁻¹x`. -/
lemma finalState_similarity (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) (T : ℝ) (x₀ : Fin n → ℝ)
    (u : ℝ → Fin m → ℝ) :
    finalState (P⁻¹ * A * P) (P⁻¹ * B) T x₀ u = P⁻¹ *ᵥ finalState A B T (P *ᵥ x₀) u := by
  have hPinv : IsUnit P⁻¹.det := by
    rw [Matrix.det_nonsing_inv]; exact hP.ringInverse
  simp only [finalState, expm_similarity A P hP, mulVec_add, mulVec_mulVec,
    mulVec_intervalIntegral P⁻¹ hPinv]
  congr 1
  · rw [Matrix.mul_assoc]
  · congr 1; ext1 τ
    rw [Matrix.mul_assoc (P⁻¹ * NormedSpace.exp (((T - τ) : ℝ) • A)) P, ← Matrix.mul_assoc P,
      Matrix.mul_nonsing_inv _ hP, Matrix.one_mul, Matrix.mul_assoc]

/-- Helper: for `k < N`, `A^k B w` lies in the range of `𝒞_N`. -/
lemma pow_mul_mulVec_mem_range_N (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {N k : ℕ} (hk : k < N) (w : Fin m → ℝ) :
    (A ^ k * B) *ᵥ w ∈ LinearMap.range (ctrbMatrixN A B N).mulVecLin := by
  classical
  refine ⟨fun p => if (p.1 : ℕ) = k then w p.2 else 0, ?_⟩
  rw [mulVecLin_apply, ctrbMatrixN_mulVec, Finset.sum_eq_single (⟨k, hk⟩ : Fin N)]
  · simp
  · intro b _ hb
    have : (b : ℕ) ≠ k := fun h => hb (Fin.ext h)
    simp only [this, ite_false]
    exact mulVec_zero _
  · simp

/-- Helper: `x(N) = Aᴺx(0) + 𝒞_N v` with `v` the reversed input sequence. -/
lemma dtState_eq_ctrb (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) (N : ℕ) :
    dtState A B x₀ u N = A ^ N *ᵥ x₀ + ctrbMatrixN A B N *ᵥ fun p => u p.1.rev p.2 := by
  rw [dtState_eq, sum_rev_pow A B N (fun k => u k), ctrbMatrixN_mulVec]

/-- Helper: reachable from the origin in `N` steps iff `rank 𝒞_N = n` (the proof of
`dt_reachableFromZero_iff`). -/
lemma dt_reachableFromZero_iff_aux (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (N : ℕ) :
    (∀ x₁ : Fin n → ℝ, ∃ u, dtState A B 0 u N = x₁) ↔ (ctrbMatrixN A B N).rank = n := by
  constructor
  · intro h
    rw [rank_eq_iff_surj]
    intro y
    obtain ⟨u, hu⟩ := h y
    rw [dtState_eq_ctrb, mulVec_zero, zero_add] at hu
    exact ⟨_, hu⟩
  · intro h x₁
    exact (dt_reachable_iff A B N).mpr h 0 x₁

/-- Helper: a single-input pair is controllable iff the square controllability matrix is
nonsingular. -/
lemma controllableOn_iff_det_ctrb (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin 1) ℝ)
    {T : ℝ} (hT : 0 < T) :
    ControllableOn A B T ↔
      ((controllabilityMatrix A B).submatrix id (fun k : Fin n => (k, (0 : Fin 1)))).det ≠ 0 := by
  rw [controllableOn_iff_rank_ctrb A B hT, rank_eq_iff_vecMul, Ne,
    ← Matrix.exists_vecMul_eq_zero_iff]
  push Not
  refine forall_congr' fun η => ?_
  have : η ᵥ* controllabilityMatrix A B = 0 ↔
      η ᵥ* (controllabilityMatrix A B).submatrix id (fun k : Fin n => (k, (0 : Fin 1))) = 0 := by
    constructor
    · intro h; ext k; exact congrFun h (k, 0)
    · intro h; ext ⟨k, j⟩; fin_cases j; exact congrFun h k
  rw [this]
  tauto

/-- If `A` is Hurwitz, the infinite-horizon Gramian `W_{c,∞}` is symmetric positive
semidefinite. The chapter 10 port has the ingredients for `Aᵀ` and `Q = BBᵀ`: symmetry
(`transpose_integral_exp_transpose_mul_mul_exp`) and the quadratic form
(`integral_quadForm_exp_smul_mulVec_eq`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 13.4. -/
@[blueprint "thm:gramianInf-posSemidef"
  (title := "The infinite-horizon Gramian is positive semidefinite")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ be Hurwitz
    (\cref{def:stability-isHurwitz}) and $B \in \mathbb{R}^{n\times m}$. Then the
    infinite-horizon Gramian $W_{c,\infty}$ (\cref{def:gramianInf}) is symmetric positive
    semidefinite.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~13.4.
  -/)
  (proof := /-- The integrand $e^{At}BB^{\mathsf{T}}e^{A^{\mathsf{T}} t}$ is symmetric, so
    $W_{c,\infty}$ is. For $x \in \mathbb{R}^n$ the entries are integrable because $A$ is Hurwitz,
    so $x^{\mathsf{T}} W_{c,\infty} x = \int_0^\infty \lVert x^{\mathsf{T}} e^{At}B\rVert_2^2\,dt
    \ge 0$. -/)]
theorem gramianInf_posSemidef (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (hA : IsHurwitz A) :
    (gramianInf A B).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · simp [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, gramianInf_transpose]
  · rw [star_trivial, (gramianInf_quad A B hA x).2]
    exact setIntegral_nonneg measurableSet_Ioi fun t _ =>
      Fintype.sum_nonneg fun i => mul_self_nonneg _

/-- If `A` is Hurwitz, `W_c(0, T) ⪯ W_{c,∞}` in the Loewner order for every real `T`:
`W_{c,∞} − W_c(0, T)` is positive semidefinite. For `T < 0` the oriented integral `W_c(0, T)`
is negative semidefinite, so the bound holds there too.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 13.4. -/
@[blueprint "thm:gramian-le-gramianInf"
  (title := "The finite-horizon Gramian is bounded by the infinite-horizon one")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ be Hurwitz
    (\cref{def:stability-isHurwitz}) and $B \in \mathbb{R}^{n\times m}$. Then for every
    $T \in \mathbb{R}$ the matrix
    \[
    W_{c,\infty} - W_c(0, T)
    \]
    is symmetric positive semidefinite, that is $W_c(0, T) \le W_{c,\infty}$, where $W_c(0, T)$
    is the Gramian (\cref{def:gramian}, an oriented integral when $T < 0$) and $W_{c,\infty}$ the
    infinite-horizon Gramian (\cref{def:gramianInf}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~13.4.
  -/)
  (proof := /-- Both Gramians are symmetric. For $x \in \mathbb{R}^n$ let
    $g(t) = \lVert x^{\mathsf{T}} e^{At}B\rVert_2^2 \ge 0$; then
    $x^{\mathsf{T}} W_c(0, T)x = \int_0^T g$ and $x^{\mathsf{T}} W_{c,\infty} x = \int_0^\infty g$,
    the latter integrable because $A$ is Hurwitz. For $T \ge 0$,
    $\int_0^T g \le \int_0^\infty g$ since $g \ge 0$ and $(0, T] \subseteq (0, \infty)$. For
    $T < 0$, $\int_0^T g = -\int_T^0 g \le 0 \le \int_0^\infty g$. -/)]
theorem gramian_le_gramianInf (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (hA : IsHurwitz A) (T : ℝ) :
    (gramianInf A B - gramian A B T).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · simp [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, gramianInf_transpose,
      gramian_transpose]
  · rw [star_trivial, sub_mulVec, dotProduct_sub, (gramianInf_quad A B hA x).2, gramian_quad,
      sub_nonneg]
    set g : ℝ → ℝ := fun t => (x ᵥ* (NormedSpace.exp ((t : ℝ) • A) * B)) ⬝ᵥ (x ᵥ* (NormedSpace.exp
        ((t : ℝ) • A) * B)) with hg
    have hg0 : ∀ t, 0 ≤ g t := fun t => Fintype.sum_nonneg fun i => mul_self_nonneg _
    have hI : 0 ≤ ∫ t in Set.Ioi 0, g t := setIntegral_nonneg measurableSet_Ioi fun t _ => hg0 t
    rcases le_or_gt 0 T with hT | hT
    · rw [intervalIntegral.integral_of_le hT]
      exact setIntegral_mono_set (gramianInf_quad A B hA x).1
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t _ => hg0 t))
        Set.Ioc_subset_Ioi_self.eventuallySubset
    · rw [intervalIntegral.integral_symm]
      have : 0 ≤ ∫ t in T..0, g t := intervalIntegral.integral_nonneg hT.le fun t _ => hg0 t
      linarith

/-- The reachable subspace `ℛ(𝒞_N)`, the range of the `N`-step controllability matrix, is
nondecreasing in `N`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 13.11. -/
@[blueprint "thm:range-ctrbMatrixN-mono"
  (title := "The reachable subspace is nondecreasing in N")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $N \le N'$. Then the ranges of the $N$- and $N'$-step controllability matrices
    (\cref{def:ctrbMatrixN}) satisfy
    \[
    \mathcal{R}(\mathcal{C}_N) \subseteq \mathcal{R}(\mathcal{C}_{N'}).
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~13.11.
  -/)
  (proof := /-- $\mathcal{C}_N v = \sum_{k<N} A^kBv_k$, and each $A^kBv_k$ with $k < N \le N'$ is
    $\mathcal{C}_{N'}$ applied to the vector that is $v_k$ in block $k$ and zero elsewhere. -/)]
theorem range_ctrbMatrixN_mono (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (N N' : ℕ) (hN : N ≤ N') :
    LinearMap.range (ctrbMatrixN A B N).mulVecLin ≤
      LinearMap.range (ctrbMatrixN A B N').mulVecLin := by
  rintro _ ⟨v, rfl⟩
  rw [mulVecLin_apply, ctrbMatrixN_mulVec]
  exact Submodule.sum_mem _ fun k _ =>
    pow_mul_mulVec_mem_range_N A B (lt_of_lt_of_le k.isLt hN) _

/-- A change of coordinates `x = Pz` transforms the Gramian as
`Ŵ_c(0, T) = P⁻¹W_c(0, T)P⁻ᵀ`, for every real `T`.

DECISION: stated for every real `T`, not only `T > 0` (the identity holds for every `T`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 13.6. -/
@[blueprint "thm:gramian-similarity"
  (title := "The Gramian under a change of coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$, let
    $P \in \mathbb{R}^{n\times n}$ be invertible and $T \in \mathbb{R}$. With
    $\hat A = P^{-1}AP$ and $\hat B = P^{-1}B$, the Gramians (\cref{def:gramian}) satisfy
    \[
    \hat W_c(0, T) = P^{-1}W_c(0, T)P^{-\mathsf{T}} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~13.6.
  -/)
  (proof := /-- $e^{\hat At} = P^{-1}e^{At}P$, so $e^{\hat At}\hat B = P^{-1}e^{At}B$ and the
    integrand of $\hat W_c(0, T)$ is
    $P^{-1}e^{At}BB^{\mathsf{T}} e^{A^{\mathsf{T}} t}P^{-\mathsf{T}}$; integrate entry by
    entry. -/)]
theorem gramian_similarity (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) (T : ℝ) :
    gramian (P⁻¹ * A * P) (P⁻¹ * B) T = P⁻¹ * gramian A B T * (P⁻¹)ᵀ := by
  have hpt : ∀ t, NormedSpace.exp ((t : ℝ) • (P⁻¹ * A * P)) * (P⁻¹ * B) * (P⁻¹ * B)ᵀ *
      (NormedSpace.exp ((t : ℝ) • (P⁻¹ * A * P)))ᵀ =
      P⁻¹ * (NormedSpace.exp ((t : ℝ) • A) * B * Bᵀ * (NormedSpace.exp ((t : ℝ) • A))ᵀ) * (P⁻¹)ᵀ :=
          by
    intro t
    rw [expm_similarity A P hP]
    have hc : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv _ hP
    simp only [transpose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P P⁻¹, hc, Matrix.one_mul, ← Matrix.mul_assoc (P⁻¹)ᵀ Pᵀ,
      ← transpose_mul, hc, transpose_one, Matrix.one_mul]
  simp only [gramian, hpt]
  exact intervalIntegral_conj P⁻¹ (P⁻¹)ᵀ _ (continuous_gramian_integrand A B) 0 T

/-- A change of coordinates preserves controllability: `(P⁻¹AP, P⁻¹B)` is controllable on
`[0, T]` iff `(A, B)` is.

DECISION: stated for each real `T` separately (`T ≤ 0` included). It implies the book's
statement, where "controllable" means controllable on `[0, T]` for every `T > 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 13.6. -/
@[blueprint "thm:controllable-similarity-iff"
  (title := "Controllability is invariant under a change of coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$, let
    $P \in \mathbb{R}^{n\times n}$ be invertible and $T \in \mathbb{R}$. Then
    $\dot z = P^{-1}APz + P^{-1}Bu$ is controllable on $[0, T]$ if and only if
    $\dot x = Ax + Bu$ is (\cref{def:controllableOn}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~13.6.
  -/)
  (proof := /-- $e^{P^{-1}APt} = P^{-1}e^{At}P$, so the final state of the transformed system
    from $z_0$ under $u$ is $P^{-1}$ times the final state of the original system from $Pz_0$
    under $u$. Steering $z_0$ to $z_1$ is steering $Pz_0$ to $Pz_1$, and $P$ is a
    bijection. -/)]
theorem controllable_similarity_iff (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) (T : ℝ) :
    ControllableOn (P⁻¹ * A * P) (P⁻¹ * B) T ↔ ControllableOn A B T := by
  have hPP : ∀ x, P *ᵥ (P⁻¹ *ᵥ x) = x := fun x => by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hP, one_mulVec]
  have hPP' : ∀ x, P⁻¹ *ᵥ (P *ᵥ x) = x := fun x => by
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ hP, one_mulVec]
  constructor
  · intro h x₀ x₁
    obtain ⟨u, hu, hx⟩ := h (P⁻¹ *ᵥ x₀) (P⁻¹ *ᵥ x₁)
    refine ⟨u, hu, ?_⟩
    rw [finalState_similarity A B P hP, hPP] at hx
    have := congrArg (P *ᵥ ·) hx
    simpa only [hPP] using this
  · intro h x₀ x₁
    obtain ⟨u, hu, hx⟩ := h (P *ᵥ x₀) (P *ᵥ x₁)
    exact ⟨u, hu, by rw [finalState_similarity A B P hP, hx, hPP']⟩

/-- A change of coordinates `x = Pz` maps the reachable subspaces: `𝓡(𝒞(P⁻¹AP, P⁻¹B))` is the
image of `𝓡(𝒞(A, B))` under `x ↦ P⁻¹x`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 13.6. -/
@[blueprint "thm:range-ctrbMatrix-similarity"
  (title := "Reachable subspaces under a change of coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and let
    $P \in \mathbb{R}^{n\times n}$ be invertible. Then
    \[
    \mathcal R\bigl(\mathcal C(P^{-1}AP, P^{-1}B)\bigr) = P^{-1}\mathcal R\bigl(\mathcal C(A,
    B)\bigr) = \{\, P^{-1}x : x \in \mathcal R(\mathcal C(A, B)) \,\}
    \]
    (\cref{def:controllabilityMatrix}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~13.6.
  -/)
  (proof := /-- By \cref{thm:ctrbMatrix-similarity},
    $\mathcal C(P^{-1}AP, P^{-1}B)v = P^{-1}(\mathcal C(A, B)v)$ for every $v$. -/)]
theorem range_ctrbMatrix_similarity (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) :
    LinearMap.range (controllabilityMatrix (P⁻¹ * A * P) (P⁻¹ * B)).mulVecLin =
      (LinearMap.range (controllabilityMatrix A B).mulVecLin).map P⁻¹.mulVecLin := by
  rw [ctrbMatrix_similarity A B P hP, Matrix.mulVecLin_mul, LinearMap.range_comp]

/-- If the discrete-time system `x(t+1) = Ax(t) + Bu(t)` is reachable in `N < n` steps (every
`x(N)` can be reached from `x(0) = 0`), then it has more than one input: `m > 1`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 13.11. -/
@[blueprint "thm:dt-reachable-lt-imp"
  (title := "Reachability in fewer than n steps needs m > 1")
  (latexEnv := "corollary")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $N < n$. If the system $x(t+1) = Ax(t) + Bu(t)$ is reachable in $N$ steps, that is, for every
    $x_1 \in \mathbb{R}^n$ there is an input sequence $u(0), u(1), \dots$ whose solution with
    $x(0) = 0$ has $x(N) = x_1$, then $m > 1$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~13.11.
  -/)
  (proof := /-- Reachability in $N$ steps gives $\operatorname{rank}\,\mathcal{C}_N = n$
    (\cref{thm:dt-reachableFromZero-iff}), and $\mathcal{C}_N$ has $Nm$ columns, so
    $n \le Nm$. If $m \le 1$ then $Nm \le N < n$, a contradiction. -/)]
theorem dt_reachable_lt_imp (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (N : ℕ) (hN : N < n)
    (h : ∀ x₁ : Fin n → ℝ, ∃ u, dtState A B 0 u N = x₁) :
    1 < m := by
  have hr := (dt_reachableFromZero_iff_aux A B N).mp h
  have hle := (ctrbMatrixN A B N).rank_le_card_width
  rw [hr, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hle
  by_contra hm
  push Not at hm
  have : N * m ≤ N := by nlinarith
  omega

/-- If `A` is Hurwitz, the Gramian `W_c(0, T)` tends to the infinite-horizon Gramian `W_{c,∞}`
as `T → ∞`, entrywise (the topology of matrices). The work is Mathlib's
`intervalIntegral_tendsto_integral_Ioi`, applied to each entry.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 13.4. -/
@[blueprint "thm:gramian-tendsto-gramianInf"
  (title := "The infinite-horizon Gramian is the limit of the Gramians")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ be Hurwitz
    (\cref{def:stability-isHurwitz}) and $B \in \mathbb{R}^{n\times m}$. Then
    \[
    \lim_{T\to\infty} W_c(0, T) = W_{c,\infty},
    \]
    entry by entry, where $W_c(0, T)$ is the Gramian (\cref{def:gramian}) and $W_{c,\infty}$ the
    infinite-horizon Gramian (\cref{def:gramianInf}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~13.4.
  -/)
  (proof := /-- Since $A$ is Hurwitz, each entry of $e^{At}BB^{\mathsf{T}}e^{A^{\mathsf{T}} t}$ is
    bounded by $Ke^{-\beta t}$ for some $K \ge 0$, $\beta > 0$, hence integrable on
    $(0, \infty)$. For an integrable function the integrals over $[0, T]$ tend to the integral
    over $(0, \infty)$ as $T \to \infty$; apply this to each entry. -/)]
theorem gramian_tendsto_gramianInf (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (hA : IsHurwitz A) :
    Tendsto (fun T => gramian A B T) atTop (𝓝 (gramianInf A B)) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  simp only [gramian, gramianInf, of_apply]
  exact intervalIntegral_tendsto_integral_Ioi 0
    (by simpa only [Matrix.mul_assoc] using integrableOn_conj A hA (B * Bᵀ) i j) tendsto_id

/-- `l13:thm:infinite` (part: positive definite iff some, equivalently every, `W_c(0,T)`)
— coverage addendum. Omitted clause, verbatim: "$W_{c,\infty}$ is
positive definite if and
only if $W_c(0, T)$ is positive definite for some (equivalently, every) $T > 0$".
The approved statement has `(gramianInf A B).PosDef ↔ ∀ T, 0 < T → ControllableOn A B T`,
which goes through controllability rather than `W_c(0, T)` and has no "for some". -/
private theorem gramianInf_posDef_iff_gramian (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (hA : IsHurwitz A) :
    ((gramianInf A B).PosDef ↔ ∃ T, 0 < T ∧ (gramian A B T).PosDef) ∧
    ((gramianInf A B).PosDef ↔ ∀ T, 0 < T → (gramian A B T).PosDef) := by
  have hall : (gramianInf A B).PosDef ↔ ∀ T, 0 < T → (gramian A B T).PosDef := by
    rw [gramianInf_posDef_iff A B hA]
    exact forall₂_congr fun T hT => controllableOn_iff_gramian_posDef A B hT
  refine ⟨⟨fun h => ⟨1, one_pos, hall.mp h 1 one_pos⟩, fun ⟨T, hT, hW⟩ => ?_⟩, hall⟩
  rw [gramianInf_posDef_iff A B hA]
  intro T' hT'
  exact (controllableOn_iff_of_pos A B hT hT').mp
    ((controllableOn_iff_gramian_posDef A B hT).mpr hW)

/-- The discrete-time system `x(t+1) = Ax(t) + Bu(t)` is reachable in `N` steps (every `x(N)` can
be reached from `x(0) = 0`, with `dtState` the state after `N` steps) if and only if the `N`-step
controllability matrix `𝒞_N` has rank `n`. ControlLib's
`isControllable_iff_controllabilityMatrix_rank_eq` is the case `N = n`, for its algebraic
`IsControllable`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 13.11. -/
@[blueprint "thm:dt-reachableFromZero-iff"
  (title := "Discrete time: reachable in N steps iff rank C_N = n")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $N \in \mathbb{N}$. The system $x(t+1) = Ax(t) + Bu(t)$ is reachable in $N$ steps, that is,
    for every $x_1 \in \mathbb{R}^n$ there is an input sequence $u(0), u(1), \dots$ whose solution
    with $x(0) = 0$ has $x(N) = x_1$, if and only if $\operatorname{rank}\,\mathcal{C}_N = n$,
    where $\mathcal{C}_N$ is the $N$-step controllability matrix (\cref{def:ctrbMatrixN}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~13.11.
  -/)
  (proof := /-- With $x(0) = 0$ the response formula gives $x(N) = \mathcal{C}_N v$, $v$ the
    stacked inputs $u(N-1), \dots, u(0)$, so reachability in $N$ steps says that
    $\mathcal{C}_N$ is onto, i.e.\ has rank $n$. Conversely, rank $n$ gives controllability in
    $N$ steps (\cref{thm:dt-reachable-iff}), in particular from $x(0) = 0$. -/)]
theorem dt_reachableFromZero_iff (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (N : ℕ) :
    (∀ x₁ : Fin n → ℝ, ∃ u, dtState A B 0 u N = x₁) ↔ (ctrbMatrixN A B N).rank = n := by
  exact dt_reachableFromZero_iff_aux A B N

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

/-- For `N ≥ n`, the discrete-time system `x(t+1) = Ax(t) + Bu(t)` is controllable in `N` steps
(every `x(0)` can be carried to every `x(N)`) if and only if the controllability matrix
`𝒞(A, B)` has rank `n`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 13.11. -/
@[blueprint "thm:dt-controllable-ge-iff"
  (title := "Discrete time: controllable in N ≥ n steps iff rank C(A, B) = n")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $N \ge n$. The system $x(t+1) = Ax(t) + Bu(t)$ is controllable in $N$ steps, that is, for all
    $x_0, x_1 \in \mathbb{R}^n$ there is an input sequence $u(0), u(1), \dots$ whose solution with
    $x(0) = x_0$ has $x(N) = x_1$, if and only if $\operatorname{rank}\,\mathcal{C}(A, B) = n$,
    where $\mathcal{C}(A, B)$ is the controllability matrix (\cref{def:controllabilityMatrix}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~13.11.
  -/)
  (proof := /-- Controllability in $N$ steps is $\operatorname{rank}\,\mathcal{C}_N = n$
    (\cref{thm:dt-reachable-iff}), i.e.\ $\mathcal{R}(\mathcal{C}_N) = \mathbb{R}^n$. For
    $N \ge n$, $\mathcal{R}(\mathcal{C}_N) = \mathcal{R}(\mathcal{C}_n)$
    (\cref{thm:range-ctrbMatrixN-eq-of-le}), and $\mathcal{C}_n = \mathcal{C}(A, B)$. -/)]
theorem dt_controllable_ge_iff (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (N : ℕ) (hN : n ≤ N) :
    (∀ x₀ x₁ : Fin n → ℝ, ∃ u, dtState A B x₀ u N = x₁) ↔ (controllabilityMatrix A B).rank = n := by
  rw [dt_reachable_iff, rank_eq_iff_range_eq_top, rank_eq_iff_range_eq_top,
    (range_ctrbMatrixN_const A B).1 N hN]
  rfl

/-- `l13:def:operator` (part: the assertions inside the definition)
The reachability operator `𝓛_r u = ∫₀ᵀ e^{A(T-τ)} B u(τ) dτ`
(dictionary entry `reachOp`): its formula, the fact that admissible inputs form
a vector space on which `⟨u, v⟩ = ∫₀ᵀ u(t)ᵀ v(t) dt` is defined (integrable) and is an inner
product (symmetric, linear in the first argument, `⟨u, u⟩ ≥ 0`, and `⟨u, u⟩ = 0` only for
`u = 0`), and linearity of `𝓛_r` on it.
DECISION: `𝓛_r` is a function on all signals, linear on admissible ones; `𝒰_T` is the
set of `Admissible T` signals (approved convention).
DECISION: definiteness is up to a.e. equality on `(0, T]` (`⟨u, u⟩ = 0 ↔ u = 0` a.e.): the
`L²` identification of the approved convention.
Binder scope: the linearity clause parenthesizes the first integral, `a * (∫ …) + b * ∫ …`; without
the parentheses Lean read the second integral
inside the first, which made the clause false. -/
private theorem reachOp_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (T : ℝ) (hT : 0 < T) :
    (∀ u : ℝ → Fin m → ℝ, reachOp A B T u = ∫ τ in (0)..T, NormedSpace.exp (((T - τ) : ℝ) • A) *ᵥ
        (B *ᵥ u τ)) ∧
    Admissible T (0 : ℝ → Fin m → ℝ) ∧
    (∀ (u v : ℝ → Fin m → ℝ) (a b : ℝ), Admissible T u → Admissible T v →
      Admissible T (a • u + b • v) ∧
      reachOp A B T (a • u + b • v) = a • reachOp A B T u + b • reachOp A B T v) ∧
    (∀ u v : ℝ → Fin m → ℝ, Admissible T u → Admissible T v →
      IntervalIntegrable (fun t => u t ⬝ᵥ v t) volume 0 T) ∧
    (∀ u v : ℝ → Fin m → ℝ, Admissible T u → Admissible T v →
      ∫ t in (0)..T, u t ⬝ᵥ v t = ∫ t in (0)..T, v t ⬝ᵥ u t) ∧
    (∀ (u v w : ℝ → Fin m → ℝ) (a b : ℝ), Admissible T u → Admissible T v → Admissible T w →
      ∫ t in (0)..T, (a • u t + b • v t) ⬝ᵥ w t =
        a * (∫ t in (0)..T, u t ⬝ᵥ w t) + b * ∫ t in (0)..T, v t ⬝ᵥ w t) ∧
    (∀ u : ℝ → Fin m → ℝ, Admissible T u →
      0 ≤ ∫ t in (0)..T, u t ⬝ᵥ u t ∧
      (∫ t in (0)..T, u t ⬝ᵥ u t = 0 ↔ u =ᵐ[volume.restrict (Set.Ioc 0 T)] 0)) := by
  have hII : ∀ u v : ℝ → Fin m → ℝ, Admissible T u → Admissible T v →
      IntervalIntegrable (fun t => u t ⬝ᵥ v t) volume 0 T := fun u v hu hv =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr (admissible_dot_integrable hu hv)
  refine ⟨fun u => rfl, MemLp.zero,
    fun u v a b hu hv => ⟨(hu.const_smul a).add (hv.const_smul b), ?_⟩,
    hII, fun u v _ _ => by simp_rw [dotProduct_comm], fun u v w a b hu hv hw => ?_,
    fun u hu => ⟨intervalIntegral.integral_nonneg hT.le fun t _ =>
      Fintype.sum_nonneg fun j => mul_self_nonneg _, ?_⟩⟩
  · simp only [reachOp_eq, Pi.add_apply, Pi.smul_apply, mulVec_add, mulVec_smul]
    rw [← intervalIntegral.integral_smul, ← intervalIntegral.integral_smul]
    exact intervalIntegral.integral_add ((reachOp_integrable A B hT.le hu).smul a)
      ((reachOp_integrable A B hT.le hv).smul b)
  · simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [intervalIntegral.integral_add ((hII u w hu hw).const_mul a) ((hII v w hv hw).const_mul b),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  · rw [intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae (f := fun t => u t ⬝ᵥ u t) hT.le
      (Filter.Eventually.of_forall fun t => by exact Fintype.sum_nonneg fun j => mul_self_nonneg _)
      (hII u u hu hu)]
    constructor
    · intro h; filter_upwards [h] with t ht; exact dotProduct_self_eq_zero.mp ht
    · intro h; filter_upwards [h] with t ht; simp [ht]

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
            B T u = x} := by
  have _ := hT -- `0 < T` is not needed
  refine ⟨⟨fun hc => ?_, fun h x₀ x₁ => ?_⟩, ?_, fun x₀ => ?_⟩
  · refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨u, hu, hx⟩ := hc 0 x
    exact ⟨u, hu, by rwa [finalState_eq_reachOp, mulVec_zero, zero_add] at hx⟩
  · obtain ⟨u, hu, hx⟩ := (Set.eq_univ_iff_forall.mp h) (x₁ - NormedSpace.exp ((T : ℝ) • A) *ᵥ x₀)
    exact ⟨u, hu, by rw [finalState_eq_reachOp, hx, add_sub_cancel]⟩
  · ext x; simp [finalState_eq_reachOp]
  · ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image, finalState_eq_reachOp]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨u, hu, rfl⟩

/-- `l13:pro:adjoint` The adjoint of `𝓛_r` is `(𝓛_r^* z)(t) = Bᵀ e^{Aᵀ(T-t)} z`
(dictionary entry `reachAdj`): it maps into `𝒰_T`, satisfies
`⟨𝓛_r u, z⟩ = ⟨u, 𝓛_r^* z⟩_{𝒰_T}` for every admissible `u` and every `z`, and
`𝓛_r 𝓛_r^*` is multiplication by `∫₀ᵀ e^{A(T-τ)} B Bᵀ e^{Aᵀ(T-τ)} dτ`.
DECISION: "is the adjoint" is stated as the defining identity of the adjoint (which
determines it up to a.e. equality). -/
private theorem reachAdj_adjoint (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (T : ℝ) (hT : 0 < T) :
    (∀ z : Fin n → ℝ, Admissible T (reachAdj A B T z)) ∧
    (∀ u : ℝ → Fin m → ℝ, Admissible T u → ∀ z : Fin n → ℝ,
      reachOp A B T u ⬝ᵥ z = ∫ t in (0)..T, u t ⬝ᵥ reachAdj A B T z t) ∧
    ∀ z : Fin n → ℝ, reachOp A B T (reachAdj A B T z) =
      (Matrix.of fun i j => ∫ τ in (0)..T, (NormedSpace.exp (((T - τ) : ℝ) • A) * B * Bᵀ *
          (NormedSpace.exp (((T - τ) : ℝ) • A))ᵀ) i j)
        *ᵥ z := by
  refine ⟨fun z => admissible_of_continuous (continuous_reachAdj A B T z) T,
    fun u hu z => reachOp_dot A B hT.le hu z, fun z => ?_⟩
  rw [reachOp_reachAdj, gramian_eq_shifted_aux]

/-- `l13:pro:range` `𝓡(𝓛_r) = 𝓡(𝓛_r 𝓛_r^*)`, `𝓝(𝓛_r^*) = 𝓡(𝓛_r)^⊥`, and `𝓛_r` is onto
iff `𝓛_r 𝓛_r^*` is invertible.
DECISION: the null space of `𝓛_r^*` consists of the `z` with `𝓛_r^* z = 0` a.e. on
`(0, T]` (approved a.e. convention); invertibility of the `n × n` matrix `𝓛_r 𝓛_r^*` is
bijectivity of `z ↦ 𝓛_r (𝓛_r^* z)`; `⊥` is with respect to the dot product. -/
private theorem range_reachOp (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (T : ℝ) (hT : 0 < T) :
    {x : Fin n → ℝ | ∃ u, Admissible T u ∧ reachOp A B T u = x} =
      Set.range (fun z => reachOp A B T (reachAdj A B T z)) ∧
    {z : Fin n → ℝ | reachAdj A B T z =ᵐ[volume.restrict (Set.Ioc 0 T)] 0} =
      {z | ∀ x ∈ {x : Fin n → ℝ | ∃ u, Admissible T u ∧ reachOp A B T u = x}, x ⬝ᵥ z = 0} ∧
    ({x : Fin n → ℝ | ∃ u, Admissible T u ∧ reachOp A B T u = x} = Set.univ ↔
      Function.Bijective (fun z => reachOp A B T (reachAdj A B T z))) := by
  have hfun : (fun z => reachOp A B T (reachAdj A B T z)) = (gramian A B T).mulVecLin := by
    ext1 z; rw [reachOp_reachAdj]; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [reachOp_image_eq A B hT, hfun]; rfl
  · ext z
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro h x ⟨u, hu, rfl⟩
      rw [reachOp_dot A B hT.le hu, intervalIntegral.integral_of_le hT.le,
        setIntegral_congr_ae (g := fun _ => (0 : ℝ)) measurableSet_Ioc, integral_zero]
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc] at h
      filter_upwards [h] with t ht hmem
      simp [ht hmem]
    · intro h
      have h0 := h _ ⟨reachAdj A B T z, admissible_of_continuous (continuous_reachAdj A B T z) T,
        rfl⟩
      rw [reachOp_dot A B hT.le (admissible_of_continuous (continuous_reachAdj A B T z) T),
        intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae
          (f := fun t => reachAdj A B T z t ⬝ᵥ reachAdj A B T z t) hT.le
          (Filter.Eventually.of_forall fun t => by
            exact Fintype.sum_nonneg fun j => mul_self_nonneg _)
          ((continuous_reachAdj A B T z).dotProduct
            (continuous_reachAdj A B T z) |>.intervalIntegrable 0 T)] at h0
      filter_upwards [h0] with t ht
      exact dotProduct_self_eq_zero.mp ht
  · rw [reachOp_image_eq A B hT, hfun]
    constructor
    · intro h
      have hs : Function.Surjective (gramian A B T).mulVecLin := fun y => by
        have : y ∈ (LinearMap.range (gramian A B T).mulVecLin : Set (Fin n → ℝ)) := by
          rw [h]; trivial
        exact this
      exact ⟨LinearMap.injective_iff_surjective.mpr hs, hs⟩
    · intro h
      exact Set.eq_univ_of_forall fun y => h.2 y

/-- `l13:pro:gramianode` As a function of the final time, `d/dT W_c(0, T) =
A W_c(0, T) + W_c(0, T) Aᵀ + B Bᵀ` for every real `T`, and `W_c(0, 0) = 0`.
DECISION: the derivative is stated entrywise (`HasDerivAt` of each entry), which avoids
choosing a norm on matrices. DECISION: the identity for every real
`T` (it holds at `T = 0` and for `T < 0` as well, not only for `T > 0`). -/
private theorem gramian_hasDerivAt (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    (∀ T : ℝ, ∀ i j : Fin n,
      HasDerivAt (fun S => gramian A B S i j)
        ((A * gramian A B T + gramian A B T * Aᵀ + B * Bᵀ) i j) T) ∧
    gramian A B 0 = 0 := by
  set C : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t => NormedSpace.exp ((t : ℝ) • A) * B * Bᵀ *
      (NormedSpace.exp ((t : ℝ) • A))ᵀ with hC
  have hCc : Continuous C := continuous_gramian_integrand A B
  refine ⟨fun T i j => ?_, by ext i j; simp [gramian]⟩
  have hftc : HasDerivAt (fun S => gramian A B S i j) (C T i j) T := by
    simp only [gramian, of_apply]
    exact ((hCc.matrix_elem i j).integral_hasStrictDerivAt 0 T).hasDerivAt
  convert hftc using 1
  -- `C T = C 0 + ∫₀ᵀ C'` with `C' = AC + CAᵀ`, and `∫₀ᵀ (AC + CAᵀ) = AW + WAᵀ`.
  have hD : ∀ t, HasDerivAt (fun s => C s i j) ((A * C t + C t * Aᵀ) i j) t := fun t =>
    (entryCLM i j).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_gramian_integrand A B t)
  have hDc : Continuous fun t => (A * C t + C t * Aᵀ) i j :=
    ((continuous_const.matrix_mul hCc).add (hCc.matrix_mul continuous_const)).matrix_elem i j
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := T)
    (fun t _ => hD t) (hDc.intervalIntegrable 0 T)
  have hlin := intervalIntegral_lyap A C hCc 0 T i j
  rw [Matrix.add_apply, show gramian A B T = Matrix.of (fun k l => ∫ t in (0)..T, C t k l) from rfl,
    ← hlin, hF]
  simp [hC]

/-- `l13:pro:notions` On `[0, T]` the following are equivalent: (i) controllability;
(ii) reachability: from `x(0) = 0` every `x(T)` can be reached; (iii) controllability to
the origin: every `x(0)` can be transferred to `x(T) = 0`. -/
private theorem controllability_notions_tfae (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (T : ℝ) (hT : 0 < T) :
    List.TFAE [ControllableOn A B T,
      ∀ x₁ : Fin n → ℝ, ∃ u, Admissible T u ∧ finalState A B T 0 u = x₁,
      ∀ x₀ : Fin n → ℝ, ∃ u, Admissible T u ∧ finalState A B T x₀ u = 0] := by
  have _ := hT -- `0 < T` is not needed
  have hsurj : (∀ x : Fin n → ℝ, ∃ u, Admissible T u ∧ reachOp A B T u = x) →
      ControllableOn A B T := fun h x₀ x₁ => by
    obtain ⟨u, hu, hx⟩ := h (x₁ - NormedSpace.exp ((T : ℝ) • A) *ᵥ x₀)
    exact ⟨u, hu, by rw [finalState_eq_reachOp, hx, add_sub_cancel]⟩
  tfae_have 1 → 2 := fun hc x₁ => hc 0 x₁
  tfae_have 2 → 1 := fun h => hsurj fun x => by
    obtain ⟨u, hu, hx⟩ := h x
    exact ⟨u, hu, by rwa [finalState_eq_reachOp, mulVec_zero, zero_add] at hx⟩
  tfae_have 1 → 3 := fun hc x₀ => hc x₀ 0
  tfae_have 3 → 1 := fun h => hsurj fun x => by
    obtain ⟨u, hu, hx⟩ := h (-(NormedSpace.exp (((-T) : ℝ) • A) *ᵥ x))
    refine ⟨u, hu, ?_⟩
    rw [finalState_eq_reachOp, mulVec_neg, mulVec_mulVec, expm_mul_expm_neg, one_mulVec] at hx
    exact ((neg_add_eq_zero).mp hx).symm
  tfae_finish

/-- `l13:pro:ellipsoid` If the system is controllable on `[0, T]`, the set `𝓔_T` of states
reachable from the origin at time `T` with an input of energy at most one equals
`{z : zᵀ W_c(0, T)⁻¹ z ≤ 1}` and `{W_c(0, T)^{1/2} v : ‖v‖₂ ≤ 1}`; its principal semi-axes
are the eigenvectors `vᵢ` of `W_c(0, T)` (an orthonormal eigenbasis exists), with lengths
`√λᵢ`. The figure of `𝓔₁` (Figure `l13:fig:ellipsoid`) is excluded (remark).
DECISION: `W^{1/2}` is any positive semidefinite `S` with `S * S = W` (one exists; it is
unique). DECISION: "semi-axis of length `√λ` in direction `v`" is stated as: for a unit
eigenvector `v` with eigenvalue `λ`, `λ > 0` and `s • v ∈ 𝓔_T ↔ |s| ≤ √λ`.
`‖v‖₂ ≤ 1` is written `v ⬝ᵥ v ≤ 1`. -/
private theorem reachable_ellipsoid (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (T : ℝ) (hT : 0 < T) (hc : ControllableOn A B T) :
    {x : Fin n → ℝ | ∃ u, Admissible T u ∧ energy T u ≤ 1 ∧ finalState A B T 0 u = x} =
      {z | z ⬝ᵥ ((gramian A B T)⁻¹ *ᵥ z) ≤ 1} ∧
    (∃ S : Matrix (Fin n) (Fin n) ℝ, S.PosSemidef ∧ S * S = gramian A B T) ∧
    (∀ S : Matrix (Fin n) (Fin n) ℝ, S.PosSemidef → S * S = gramian A B T →
      {x : Fin n → ℝ | ∃ u, Admissible T u ∧ energy T u ≤ 1 ∧ finalState A B T 0 u = x} =
        {x | ∃ v : Fin n → ℝ, v ⬝ᵥ v ≤ 1 ∧ x = S *ᵥ v}) ∧
    (∃ (v : Fin n → Fin n → ℝ) (lam : Fin n → ℝ),
      (∀ i j, v i ⬝ᵥ v j = if i = j then 1 else 0) ∧
      ∀ i, gramian A B T *ᵥ v i = lam i • v i) ∧
    ∀ (lam : ℝ) (v : Fin n → ℝ), v ⬝ᵥ v = 1 → gramian A B T *ᵥ v = lam • v →
      0 < lam ∧ ∀ s : ℝ,
        (s • v ∈ {x : Fin n → ℝ | ∃ u, Admissible T u ∧ energy T u ≤ 1 ∧
          finalState A B T 0 u = x} ↔ |s| ≤ Real.sqrt lam) := by
  have hpd := (controllableOn_iff_gramian_posDef A B hT).mp hc
  have hWu : IsUnit (gramian A B T).det := isUnit_iff_ne_zero.mpr hpd.det_pos.ne'
  have hE : {x : Fin n → ℝ | ∃ u, Admissible T u ∧ energy T u ≤ 1 ∧ finalState A B T 0 u = x} =
      {z | z ⬝ᵥ ((gramian A B T)⁻¹ *ᵥ z) ≤ 1} := by
    ext x
    constructor
    · rintro ⟨u, hu, he, rfl⟩
      obtain ⟨-, -, hE', hmin⟩ := minEnergy A B hT hc 0 (finalState A B T 0 u)
      simp only [mulVec_zero, sub_zero] at hE' hmin
      rw [Set.mem_ofPred_eq]
      rw [← hE']
      exact (hmin u hu rfl).trans he
    · intro hx
      obtain ⟨hadm, hfin, hen, -⟩ := minEnergy A B hT hc 0 x
      simp only [mulVec_zero, sub_zero] at hadm hfin hen
      exact ⟨_, hadm, hen ▸ hx, hfin⟩
  refine ⟨hE, exists_psd_sqrt hpd.posSemidef, fun S hS hSS => ?_, ?_, fun lam v hv hev => ?_⟩
  · have hSt : Sᵀ = S := by
      have := hS.1; rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
    have hSu : IsUnit S.det := by
      have := hWu; rw [← hSS, det_mul] at this; exact isUnit_of_mul_isUnit_left this
    rw [hE]
    ext x
    constructor
    · intro hx
      have hx' : x = S *ᵥ (S⁻¹ *ᵥ x) := by
        rw [mulVec_mulVec, mul_nonsing_inv _ hSu, one_mulVec]
      refine ⟨S⁻¹ *ᵥ x, ?_, hx'⟩
      rw [← dotProduct_sq_inv_mulVec hSt hSu, ← hx', hSS]
      exact hx
    · rintro ⟨v, hv, rfl⟩
      rw [Set.mem_ofPred_eq]
      rw [← hSS, dotProduct_sq_inv_mulVec hSt hSu]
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
    have hinv : (gramian A B T)⁻¹ *ᵥ v = lam⁻¹ • v := by
      conv_lhs => rw [show v = lam⁻¹ • (lam • v) by
        rw [smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]]
      rw [mulVec_smul, ← hev, mulVec_mulVec, nonsing_inv_mul _ hWu, one_mulVec]
    refine ⟨hlam, fun s => ?_⟩
    rw [hE, Set.mem_ofPred_eq, mulVec_smul, hinv, smul_smul, smul_dotProduct, dotProduct_smul, hv,
      Real.le_sqrt (abs_nonneg _) hlam.le, sq_abs, smul_eq_mul, smul_eq_mul, mul_one,
      ← mul_assoc, ← sq, mul_inv_le_iff₀ hlam, one_mul]

/-- `l13:thm:main` (part: (i)–(v) and the Hurwitz clause) For any `T > 0` the following are
equivalent: (i) controllable on `[0, T]`; (ii) `W_c(0, T)` invertible; (iii)
`rank 𝒞(A, B) = n`; (iv) no left eigenvector `η` of `A` has `ηᵀB = 0`; (v)
`rank [λI - A, B] = n` for every `λ ∈ σ(A)`. When `A` is Hurwitz, each is also equivalent to
positive definiteness of the solution of `AW + WAᵀ = -BBᵀ`. Condition (vi) is
`controllability_tfae_jordan`. (Split from one statement so that (i)–(v) can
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
      (ControllableOn A B T ↔ W.PosDef)) := by
  refine ⟨?_, fun hA W hW => ?_⟩
  · tfae_have 1 ↔ 2 := controllableOn_iff_isUnit_det A B hT
    tfae_have 1 ↔ 3 := controllableOn_iff_rank_ctrb A B hT
    tfae_have 1 ↔ 4 := by
      rw [← not_iff_not, not_not, not_controllableOn_iff_exists_left_eigvec A B hT]
      exact ⟨fun ⟨η, μ, h⟩ => ⟨μ, η, h⟩, fun ⟨μ, η, h⟩ => ⟨η, μ, h⟩⟩
    tfae_have 1 ↔ 5 := controllableOn_iff_pbh_rank A B hT
    tfae_finish
  · rw [gramianInf_unique A B hA W hW, gramianInf_posDef_iff A B hA]
    exact ⟨fun hc T' hT' => (controllableOn_iff_of_pos A B hT hT').mp hc, fun h => h T hT⟩

/-- The two forms of the Gramian:
`W_c(0, T) = ∫₀ᵀ e^{A(T-τ)}BBᵀe^{Aᵀ(T-τ)} dτ`, entry by entry, for every real `T`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 13.3. -/
@[blueprint "thm:gramian-eq-shifted"
  (title := "The two forms of the Gramian")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $T \in \mathbb{R}$. Then (\cref{def:gramian})
    \[
    W_c(0, T) = \int_0^T e^{A(T-\tau)}BB^{\mathsf{T}} e^{A^{\mathsf{T}}(T-\tau)}\,d\tau ,
    \]
    integrated entry by entry.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~13.3.
  -/)
  (proof := /-- Substitute $t = T - \tau$ in each entry of
    $\int_0^T e^{At}BB^{\mathsf{T}} e^{A^{\mathsf{T}} t}\,dt$. -/)]
theorem gramian_eq_shifted (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (T : ℝ) :
    gramian A B T =
      Matrix.of fun i j => ∫ τ in (0)..T, (NormedSpace.exp (((T - τ) : ℝ) • A) * B * Bᵀ *
          (NormedSpace.exp (((T - τ) : ℝ) • A))ᵀ) i j := by
  exact gramian_eq_shifted_aux A B T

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
      {z | ∀ t ∈ Set.Icc 0 T, z ᵥ* (NormedSpace.exp ((t : ℝ) • A) * B) = 0} := by
  refine ⟨controllableOn_iff_isUnit_det A B hT, reachOp_image_eq A B hT, ?_, ?_⟩
  · rw [reachOp_image_eq A B hT]
    ext z
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe, LinearMap.mem_range, LinearMap.mem_ker,
      mulVecLin_apply, forall_exists_index, forall_apply_eq_imp_iff]
    constructor
    · intro h
      exact ((gramian_posSemidef A B hT.le).dotProduct_mulVec_zero_iff (x := z)).mp
        (by rw [star_trivial, dotProduct_comm]; exact h z)
    · intro h y
      rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, gramian_transpose, h,
        zero_dotProduct]
  · ext z
    simp only [SetLike.mem_coe, LinearMap.mem_ker, mulVecLin_apply, Set.mem_ofPred_eq]
    exact gramian_mulVec_eq_zero_iff A B hT z

/-- `l13:cor:reachable` (part: null spaces, reachable set, dimension) The approved
`range_gramian_eq_range_ctrb` states `𝓡(W_c(0, T)) = 𝓡(𝒞)`. The corollary also says
"$\nullspace(W_c(0, T)) = \nullspace(\CC^\T)$", and "The set of states reachable from the
origin, at any positive time, is the column space of the controllability matrix, and
$\vdim\RR(\CC) = \rank\,\CC$". -/
private theorem reachable_parts (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    (∀ T : ℝ, 0 < T →
      LinearMap.ker (gramian A B T).mulVecLin = LinearMap.ker (controllabilityMatrix A
          B)ᵀ.mulVecLin ∧
      {x : Fin n → ℝ | ∃ u, Admissible T u ∧ finalState A B T 0 u = x} =
        (LinearMap.range (controllabilityMatrix A B).mulVecLin : Set (Fin n → ℝ))) ∧
    Module.finrank ℝ (LinearMap.range (controllabilityMatrix A B).mulVecLin) =
        (controllabilityMatrix A B).rank := by
  refine ⟨fun T hT => ⟨?_, ?_⟩, rfl⟩
  · ext z
    simp only [LinearMap.mem_ker, mulVecLin_apply]
    rw [gramian_mulVec_eq_zero_iff A B hT, mulVec_transpose, vecMul_ctrbMatrix_eq_zero_iff]
    exact ⟨fun h => vecMul_pow_eq_zero A B z hT h, fun h t _ => vecMul_expm_eq_zero A B z h t⟩
  · have h1 : {x : Fin n → ℝ | ∃ u, Admissible T u ∧ finalState A B T 0 u = x} =
        {x | ∃ u, Admissible T u ∧ reachOp A B T u = x} := by
      ext x; simp [finalState_eq_reachOp]
    rw [h1, reachOp_image_eq A B hT, range_gramian_eq_range_ctrb A B hT]

/-- PBH rank test: for `T > 0`, `ẋ = Ax + Bu` is controllable on `[0, T]` iff
`rank [sI - A, B] = n` for every `s ∈ ℂ`. The matrix `[sI - A, B]` is ControlLib's
`hautusControllabilityMatrix`, and ControlLib's algebraic version, for complex `A` and `B`, is
`isControllable_iff_hautus`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 13.8. -/
@[blueprint "thm:pbh-rank-all"
  (title := "PBH rank test")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$, read as
    complex matrices (\cref{def:matrix-complexify}), and $T > 0$. The system
    $\dot x = Ax + Bu$ is controllable on $[0, T]$ (\cref{def:controllableOn}) if and only if
    \[
    \operatorname{rank}\begin{bmatrix}sI - A & B\end{bmatrix} = n
    \qquad \text{for every } s \in \mathbb{C}
    \]
    (\cref{def:hautusControllabilityMatrix}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~13.8.
  -/)
  (proof := /-- If $s \notin \sigma(A)$, $sI - A$ is invertible and the rank is already $n$.
    So the condition for every $s$ is the condition for every $s \in \sigma(A)$, which is
    \cref{thm:controllableOn-iff-pbh-rank}. -/)]
theorem pbh_rank_all (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (T : ℝ) (hT : 0 < T) :
    ControllableOn A B T ↔
      ∀ s : ℂ, (fromCols (s • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify B)).rank =
          n := by
  rw [controllableOn_iff_pbh_rank A B hT]
  refine ⟨fun h s => ?_, fun h s _ => h s⟩
  rw [rank_pbh_iff]
  intro η hA hB
  by_contra hη
  exact hη ((rank_pbh_iff A B s).mp (h s (mem_spectrum_of_left_eigvec hη hA)) η hA hB)

/-- Helper (no book label, l13:thm:modal): `rank P` plus the dimension of the left null space of
`P` is the number of rows. -/
lemma rank_add_finrank_ker_transpose_mulVecLin_complex (P : Matrix (Fin n) κ ℂ) :
    P.rank + Module.finrank ℂ (LinearMap.ker Pᵀ.mulVecLin) = n := by
  rw [← rank_transpose, Matrix.rank, LinearMap.finrank_range_add_finrank_ker,
    Module.finrank_fin_fun]

/-- Helper (no book label, l13:thm:modal): for `η` vanishing off `S`, `ηᵀX` only sees the rows
of `X` in `S`. -/
lemma vecMul_eq_vecMul_submatrix_of_support {κ' : Type*} (S : Finset (Fin n)) (X : Matrix (Fin n) κ'
    ℂ)
    (η : Fin n → ℂ) (hη : ∀ i ∉ S, η i = 0) :
    η ᵥ* X = (fun i : S => η i) ᵥ* X.submatrix (fun i : S => (i : Fin n)) id := by
  ext j
  simp only [vecMul, dotProduct, submatrix_apply, id]
  rw [Finset.sum_coe_sort S (fun i => η i * X i j)]
  exact (Finset.sum_subset (Finset.subset_univ S) fun i _ hi => by rw [hη i hi, zero_mul]).symm

/-- Helper (no book label, l13:thm:modal): if the left null space of `Q` consists of the `η`
vanishing off `S` with `ηᵀX = 0`, then `rank Q + |S| = n + rank X_S` (`X_S` the rows of `X`
in `S`). -/
lemma rank_add_card_eq_of_vecMul_eq_zero_iff {κ' : Type*} [Fintype κ'] (Q : Matrix (Fin n) κ ℂ)
    (X : Matrix (Fin n) κ' ℂ) (S : Finset (Fin n))
    (hQ : ∀ η : Fin n → ℂ, η ᵥ* Q = 0 ↔ (∀ i ∉ S, η i = 0) ∧ η ᵥ* X = 0) :
    Q.rank + S.card = n + (X.submatrix (fun i : S => (i : Fin n)) id).rank := by
  set XS := X.submatrix (fun i : S => (i : Fin n)) id
  have h1 := rank_add_finrank_ker_transpose_mulVecLin_complex Q
  have h2 : XS.rank + Module.finrank ℂ (LinearMap.ker XSᵀ.mulVecLin) = S.card := by
    rw [← rank_transpose, Matrix.rank, LinearMap.finrank_range_add_finrank_ker,
      Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  set K := LinearMap.ker Qᵀ.mulVecLin
  set K' := LinearMap.ker XSᵀ.mulVecLin
  have memK : ∀ η, η ∈ K ↔ (∀ i ∉ S, η i = 0) ∧ η ᵥ* X = 0 := fun η => by
    rw [← hQ, LinearMap.mem_ker, mulVecLin_apply, mulVec_transpose]
  have memK' : ∀ ζ, ζ ∈ K' ↔ ζ ᵥ* XS = 0 := fun ζ => by
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_transpose]
  let r : (Fin n → ℂ) →ₗ[ℂ] (S → ℂ) := LinearMap.funLeft ℂ ℂ (fun i : S => (i : Fin n))
  let g : K →ₗ[ℂ] K' := LinearMap.codRestrict K' (r.comp K.subtype) (fun η => by
    have hη := (memK η).1 η.2
    rw [memK']
    have := vecMul_eq_vecMul_submatrix_of_support S X η hη.1
    change (fun i : S => (η : Fin n → ℂ) i) ᵥ* X.submatrix (fun i : S => (i : Fin n)) id = 0
    rw [← this, hη.2])
  have hg : Function.Bijective g := by
    constructor
    · intro a b hab
      have hab' : ∀ i : S, (a : Fin n → ℂ) i = (b : Fin n → ℂ) i := fun i =>
        congrFun (congrArg Subtype.val hab) i
      have ha := ((memK a).1 a.2).1
      have hb := ((memK b).1 b.2).1
      apply Subtype.ext
      funext i
      by_cases hi : i ∈ S
      · exact hab' ⟨i, hi⟩
      · rw [ha i hi, hb i hi]
    · intro ζ
      let η : Fin n → ℂ := fun i => if h : i ∈ S then (ζ : S → ℂ) ⟨i, h⟩ else 0
      have hsupp : ∀ i ∉ S, η i = 0 := fun i hi => by simp [η, hi]
      have hres : (fun i : S => η i) = (ζ : S → ℂ) := by
        funext i; simp [η, i.2]
      have hηK : η ∈ K := by
        rw [memK]
        refine ⟨hsupp, ?_⟩
        rw [vecMul_eq_vecMul_submatrix_of_support S X η hsupp, hres]
        exact (memK' ζ).1 ζ.2
      exact ⟨⟨η, hηK⟩, Subtype.ext hres⟩
  have hfin : Module.finrank ℂ K = Module.finrank ℂ K' :=
    (LinearEquiv.ofBijective g hg).finrank_eq
  omega

/-- Helper (no book label, l13:thm:modal): for `J` in Jordan form, `ηᵀ(μI - J) = 0` iff `η`
vanishes off the last rows of the Jordan blocks for `μ`. -/
lemma vecMul_smul_one_sub_eq_zero_iff_of_isJordanForm {J : Matrix (Fin n) (Fin n) ℂ} (hJ :
    IsJordanForm J)
    (μ : ℂ) (η : Fin n → ℂ) :
    η ᵥ* (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - J) = 0 ↔
      ∀ i ∉ jordanLastRows J μ, η i = 0 := by
  have hN : ∀ i j : Fin n, (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - J) i j =
      (if i = j then μ else 0) - J i j := fun i j => by
    simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
  have memL : ∀ i, i ∈ jordanLastRows J μ ↔
      J i i = μ ∧ ∀ j : Fin n, (j : ℕ) = (i : ℕ) + 1 → J i j = 0 := fun i => by
    simp [jordanLastRows]
  constructor
  · intro h
    have hcol : ∀ j, ∑ k, η k * ((if k = j then μ else 0) - J k j) = 0 := fun j => by
      have := congrFun h j
      simpa [vecMul, dotProduct, hN] using this
    suffices H : ∀ k : ℕ, ∀ i : Fin n, (i : ℕ) = k → i ∉ jordanLastRows J μ → η i = 0 from
      fun i hi => H i i rfl hi
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    intro i hik hi
    rw [memL] at hi
    by_cases hii : J i i = μ
    · push Not at hi
      obtain ⟨j, hj, hJij⟩ := hi hii
      have h1 : J i j = 1 ∧ J i i = J j j := (hJ.2 i j hj).resolve_left hJij
      have hij : i ≠ j := fun e => by subst e; omega
      have hc := hcol j
      rw [Finset.sum_eq_single i] at hc
      · simpa [hij, h1.1] using hc
      · intro k _ hki
        by_cases hkj : k = j
        · subst hkj; simp [← h1.2, hii]
        · have h2 : (j : ℕ) ≠ k := fun e => hkj (Fin.ext e.symm)
          have h3 : (j : ℕ) ≠ k + 1 := fun e => hki (Fin.ext (by omega))
          simp [hkj, hJ.1 k j h2 h3]
      · simp
    · have hc := hcol i
      rw [Finset.sum_eq_single i] at hc
      · simp only [ite_true] at hc
        rcases mul_eq_zero.1 hc with h | h
        · exact h
        · exact absurd (sub_eq_zero.1 h).symm hii
      · intro k _ hki
        have hne : (i : ℕ) ≠ k := fun e => hki (Fin.ext e.symm)
        by_cases hk1 : (i : ℕ) = k + 1
        · rcases hJ.2 k i hk1 with h0 | ⟨_, hkk⟩
          · simp [hki, h0]
          · have hkL : k ∉ jordanLastRows J μ := by
              rw [memL]; rintro ⟨hk, -⟩; exact hii (by rw [← hkk]; exact hk)
            rw [ih k (by omega) k rfl hkL, zero_mul]
        · simp [hki, hJ.1 k i hne hk1]
      · simp
  · intro h
    ext j
    simp only [vecMul, dotProduct, Pi.zero_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i ∈ jordanLastRows J μ
    · rw [memL] at hi
      rw [hN]
      by_cases hij : i = j
      · subst hij; simp [hi.1]
      · by_cases hj1 : (j : ℕ) = (i : ℕ) + 1
        · simp [hij, hi.2 j hj1]
        · have hne : (j : ℕ) ≠ i := fun e => hij (Fin.ext e.symm)
          simp [hij, hJ.1 i j hne hj1]
    · rw [h i hi, zero_mul]

/-- Helper (no book label, l13:thm:modal): `ηᵀ[P, X] = 0` iff `ηᵀP = 0` and `ηᵀX = 0`. -/
lemma vecMul_fromCols_eq_zero_iff {κ₁ κ₂ : Type*} (P : Matrix (Fin n) κ₁ ℂ)
    (X : Matrix (Fin n) κ₂ ℂ) (η : Fin n → ℂ) :
    η ᵥ* fromCols P X = 0 ↔ η ᵥ* P = 0 ∧ η ᵥ* X = 0 := by
  rw [vecMul_fromCols]
  constructor
  · intro h
    exact ⟨funext fun j => congrFun h (Sum.inl j), funext fun j => congrFun h (Sum.inr j)⟩
  · rintro ⟨h1, h2⟩
    funext j
    rcases j with j | j
    · exact congrFun h1 j
    · exact congrFun h2 j

/-- Helper (no book label, l13:thm:modal): the rows of `X` indexed by `S` are linearly
independent iff the submatrix `X_S` has rank `|S|`. -/
lemma linearIndependent_rows_iff_rank_submatrix (S : Finset (Fin n)) (X : Matrix (Fin n) κ ℂ) :
    LinearIndependent ℂ (fun i : S => X (i : Fin n)) ↔
      (X.submatrix (fun i : S => (i : Fin n)) id).rank = S.card := by
  rw [linearIndependent_iff_card_eq_finrank_span, rank_eq_finrank_span_row, Fintype.card_coe,
    Set.finrank, eq_comm]
  rfl

/-- Helper (no book label, l13:thm:modal): `M⁻¹(μI - A)M = μI - M⁻¹AM` for invertible `M`. -/
lemma conj_smul_one_sub (A M : Matrix (Fin n) (Fin n) ℂ) (hM : IsUnit M.det) (μ : ℂ) :
    M⁻¹ * (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - A) * M =
      μ • (1 : Matrix (Fin n) (Fin n) ℂ) - M⁻¹ * A * M := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    nonsing_inv_mul _ hM]

/-- Helper (no book label, l13:thm:modal): similarity does not change `rank (μI - A)`. -/
lemma rank_smul_one_sub_conj (A M : Matrix (Fin n) (Fin n) ℂ) (hM : IsUnit M.det) (μ : ℂ) :
    (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - M⁻¹ * A * M).rank =
      (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - A).rank := by
  rw [← conj_smul_one_sub A M hM μ, rank_mul_eq_left_of_isUnit_det _ _ hM,
    rank_mul_eq_right_of_isUnit_det _ _ (isUnit_nonsing_inv_det M hM)]

/-- Helper (no book label, l13:thm:modal): similarity does not change `rank [μI - A, B]`
(with `B ↦ M⁻¹B`). -/
lemma rank_fromCols_smul_one_sub_conj (A M : Matrix (Fin n) (Fin n) ℂ)
    (B : Matrix (Fin n) κ ℂ) (hM : IsUnit M.det) (μ : ℂ) :
    (fromCols (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - M⁻¹ * A * M) (M⁻¹ * B)).rank =
      (fromCols (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - A) B).rank := by
  classical
  have e : fromCols (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - M⁻¹ * A * M) (M⁻¹ * B) =
      M⁻¹ * fromCols (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - A) B *
        fromBlocks M 0 0 (1 : Matrix κ κ ℂ) := by
    rw [mul_fromCols, fromCols_mul_fromBlocks, ← conj_smul_one_sub A M hM μ]
    simp [Matrix.mul_assoc]
  have hdet : IsUnit (fromBlocks M 0 0 (1 : Matrix κ κ ℂ)).det := by
    rw [det_fromBlocks_zero₂₁, det_one, mul_one]; exact hM
  rw [e, rank_mul_eq_left_of_isUnit_det _ _ hdet,
    rank_mul_eq_right_of_isUnit_det _ _ (isUnit_nonsing_inv_det M hM)]

/-- Helper (no book label, l13:thm:modal): `dim 𝒩(P) + rank P = n` for a square `P`. -/
lemma rank_add_finrank_ker_mulVecLin (P : Matrix (Fin n) (Fin n) ℂ) :
    P.rank + Module.finrank ℂ (LinearMap.ker P.mulVecLin) = n := by
  rw [Matrix.rank, LinearMap.finrank_range_add_finrank_ker, Module.finrank_fin_fun]

/-- Helper (no book label, l13:thm:modal): for `J` in Jordan form,
`rank (μI - J) + |last rows for μ| = n`. -/
lemma rank_smul_one_sub_add_card_jordanLastRows {J : Matrix (Fin n) (Fin n) ℂ} (hJ : IsJordanForm J)
    (μ : ℂ) :
    (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - J).rank + (jordanLastRows J μ).card = n := by
  have := rank_add_card_eq_of_vecMul_eq_zero_iff (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - J)
    (0 : Matrix (Fin n) (Fin 0) ℂ) (jordanLastRows J μ) fun η => by
      rw [vecMul_smul_one_sub_eq_zero_iff_of_isJordanForm hJ, vecMul_zero]
      simp
  rw [this]
  simp

/-- For `J = M⁻¹AM` in Jordan form, the number of Jordan blocks of `J` for `μ` (counted by their
last rows) is the geometric multiplicity `dim 𝒩(μI - A)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 13.9. -/
@[blueprint "thm:card-jordanLastRows-eq-finrank-ker"
  (title := "Modal test: the number of Jordan blocks")
  (latexEnv := "lemma")
  (statement := /-- Let $A, M \in \mathbb{C}^{n\times n}$ with $M$ invertible and
    $J = M^{-1}AM$ in Jordan form (\cref{def:isJordanForm}), and let $\mu \in \mathbb{C}$. The
    number of last rows of Jordan blocks of $J$ for $\mu$ (\cref{def:jordanLastRows}), that is,
    the number of Jordan blocks for $\mu$, equals
    $\dim_{\mathbb{C}} \mathcal N(\mu I - A)$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~13.9.
  -/)
  (proof := /-- In $\mu I - J$ the rows of blocks for other eigenvalues and all but the last row
    of each $\mu$-block have private pivot columns, while the last rows of the $\mu$-blocks are
    zero. So $\operatorname{rank}(\mu I - J) = n - L$ with $L$ the number of $\mu$-blocks.
    Similarity preserves rank, $\operatorname{rank}(\mu I - A) = n - L$, and by rank--nullity
    $\dim \mathcal N(\mu I - A) = L$. -/)]
lemma card_jordanLastRows_eq_finrank_ker (A M : Matrix (Fin n) (Fin n) ℂ) (hM : IsUnit M.det)
    (hJ : IsJordanForm (M⁻¹ * A * M)) (μ : ℂ) :
    (jordanLastRows (M⁻¹ * A * M) μ).card =
      Module.finrank ℂ (LinearMap.ker (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - A).mulVecLin) := by
  have h1 := rank_smul_one_sub_add_card_jordanLastRows hJ μ
  have h2 := rank_add_finrank_ker_mulVecLin (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - A)
  rw [rank_smul_one_sub_conj A M hM μ] at h1
  omega

/-- Helper (no book label, l13:thm:modal): for `J` in Jordan form,
`rank [μI - J, X] + |L| = n + rank X_L`, `L` the last rows of the blocks for `μ`. -/
lemma rank_fromCols_add_card_jordanLastRows {J : Matrix (Fin n) (Fin n) ℂ} (hJ : IsJordanForm J)
    (μ : ℂ)
    (X : Matrix (Fin n) κ ℂ) :
    (fromCols (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - J) X).rank + (jordanLastRows J μ).card =
      n + (X.submatrix (fun i : jordanLastRows J μ => (i : Fin n)) id).rank :=
  rank_add_card_eq_of_vecMul_eq_zero_iff _ X _ fun η => by
    rw [vecMul_fromCols_eq_zero_iff, vecMul_smul_one_sub_eq_zero_iff_of_isJordanForm hJ]

/-- Modal test for one eigenvalue: for a Jordan form `J = M⁻¹AM` and `B̂ = M⁻¹B`,
`rank [μI - A, B] = n` iff the rows of `B̂` at the last rows of the Jordan blocks for `μ` are
linearly independent.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 13.9. -/
@[blueprint "thm:rank-fromCols-eq-iff-linearIndependent-jordanLastRows"
  (title := "Modal test for one eigenvalue")
  (latexEnv := "lemma")
  (statement := /-- Let $A, M \in \mathbb{C}^{n\times n}$ with $M$ invertible and
    $J = M^{-1}AM$ in Jordan form (\cref{def:isJordanForm}), let $B \in \mathbb{C}^{n\times m}$
    (the columns indexed by a finite set), $\hat B = M^{-1}B$, and $\mu \in \mathbb{C}$. Then
    \[
    \operatorname{rank}\begin{bmatrix}\mu I - A & B\end{bmatrix} = n
    \]
    if and only if the rows of $\hat B$ at the last rows of the Jordan blocks of $J$ for $\mu$
    (\cref{def:jordanLastRows}) are linearly independent.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~13.9.
  -/)
  (proof := /-- $[\mu I - J\ \ \hat B] = M^{-1}[\mu I - A\ \ B]\,\mathrm{diag}(M, I)$ has the
    same rank as $[\mu I - J\ \ \hat B]$. Counting rows block by block (every row other than the
    last rows of the $\mu$-blocks owns a pivot column of $\mu I - J$),
    $\operatorname{rank}[\mu I - J\ \ \hat B] + L = n + \operatorname{rank}\hat B_\mu$, with
    $L$ the number of $\mu$-blocks and $\hat B_\mu$ the $L$ selected rows. So the rank is $n$
    exactly when $\operatorname{rank}\hat B_\mu = L$, that is, when those rows are linearly
    independent. -/)]
lemma rank_fromCols_eq_iff_linearIndependent_jordanLastRows (A M : Matrix (Fin n) (Fin n) ℂ)
    (B : Matrix (Fin n) κ ℂ) (hM : IsUnit M.det) (hJ : IsJordanForm (M⁻¹ * A * M)) (μ : ℂ) :
    (fromCols (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - A) B).rank = n ↔
      LinearIndependent ℂ
        (fun i : jordanLastRows (M⁻¹ * A * M) μ => (M⁻¹ * B) (i : Fin n)) := by
  have h := rank_fromCols_add_card_jordanLastRows hJ μ (M⁻¹ * B)
  have hle := rank_le_card_height
    ((M⁻¹ * B).submatrix (fun i : jordanLastRows (M⁻¹ * A * M) μ => (i : Fin n)) id)
  rw [Fintype.card_coe] at hle
  rw [rank_fromCols_smul_one_sub_conj A M B hM μ] at h
  rw [linearIndependent_rows_iff_rank_submatrix]
  omega

/-- Modal test: for a Jordan form `J = M⁻¹AM` (over `ℂ`), `B̂ = M⁻¹B` and `T > 0`, `ẋ = Ax + Bu`
is controllable on `[0, T]` iff for every eigenvalue `ν ∈ σ(A)` the rows of `B̂` at the last
rows of the Jordan blocks for `ν` are linearly independent.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 13.9. -/
@[blueprint "thm:controllableOn-iff-linearIndependent-jordanLastRows"
  (title := "Modal test")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $B \in \mathbb{R}^{n\times m}$, read
    as complex matrices (\cref{def:matrix-complexify}), let $M \in \mathbb{C}^{n\times n}$ be
    invertible with $J = M^{-1}AM$ in Jordan form (\cref{def:isJordanForm}), let
    $\hat B = M^{-1}B$, and let $T > 0$. The system $\dot x = Ax + Bu$ is controllable on
    $[0, T]$ (\cref{def:controllableOn}) if and only if, for every $\nu \in \sigma(A)$, the
    rows of $\hat B$ at the last rows of the Jordan blocks of $J$ for $\nu$
    (\cref{def:jordanLastRows}) are linearly independent.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~13.9.
  -/)
  (proof := /-- Combine the PBH rank test at the eigenvalues
    (\cref{thm:controllableOn-iff-pbh-rank}) with the modal test for one eigenvalue
    (\cref{thm:rank-fromCols-eq-iff-linearIndependent-jordanLastRows}). -/)]
lemma controllableOn_iff_linearIndependent_jordanLastRows (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (M : Matrix (Fin n) (Fin n) ℂ) (hM : IsUnit M.det)
    (hJ : IsJordanForm (M⁻¹ * complexify A * M)) {T : ℝ} (hT : 0 < T) :
    ControllableOn A B T ↔
      ∀ ν ∈ spectrum ℂ (complexify A), LinearIndependent ℂ
        (fun i : jordanLastRows (M⁻¹ * complexify A * M) ν => (M⁻¹ * complexify B) (i : Fin n)) :=
            by
  rw [controllableOn_iff_pbh_rank A B hT]
  exact forall₂_congr fun ν _ => rank_fromCols_eq_iff_linearIndependent_jordanLastRows (complexify
      A) M
      (complexify B) hM hJ ν

/-- `l13:thm:modal` Let `J = M⁻¹AM` be a Jordan form of `A` (over `ℂ`), `B̂ = M⁻¹B`, `λ` an
eigenvalue of `A` of geometric multiplicity `g`, and `B̂_λ` the rows of `B̂` at the last
rows of the Jordan blocks of `J` for `λ`. Then `J` has exactly `g` blocks for `λ`,
`rank [λI - J, B̂] = (n - g) + rank B̂_λ`, the mode `λ` is controllable iff the rows of
`B̂_λ` are linearly independent, and the system is controllable iff this holds for every
`λ ∈ σ(A)`.
DECISION: Jordan form = `IsJordanForm` (upper bidiagonal, superdiagonal entries
`0`/`1`, a `1` joining equal diagonal entries); last rows = `jordanLastRows`;
`g = dim 𝓝(λI - A)` over `ℂ`. DECISION: "the mode `λ` is controllable" means
`rank [λI - A, B] = n` (the PBH rank condition at `λ`).
Uses `l04:thm:jordan` (Jordan canonical form, proved): the claim that `J` has exactly `g`
blocks for `λ` is its part (i), and the rank count rests on the block structure. -/
private theorem modal_test (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (M : Matrix (Fin n) (Fin n) ℂ) (hM : IsUnit M.det) (hJ : IsJordanForm (M⁻¹ * complexify A * M))
    (μ : ℂ) (hμ : μ ∈ spectrum ℂ (complexify A)) :
    (jordanLastRows (M⁻¹ * complexify A * M) μ).card =
      Module.finrank ℂ
        (LinearMap.ker (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A).mulVecLin) ∧
    (fromCols (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - M⁻¹ * complexify A * M) (M⁻¹ * complexify
        B)).rank =
      (n - Module.finrank ℂ
        (LinearMap.ker (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A).mulVecLin)) +
      ((M⁻¹ * complexify B).submatrix
        (fun i : jordanLastRows (M⁻¹ * complexify A * M) μ => (i : Fin n)) id).rank ∧
    ((fromCols (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify B)).rank = n ↔
      LinearIndependent ℂ
        (fun i : jordanLastRows (M⁻¹ * complexify A * M) μ => (M⁻¹ * complexify B) (i : Fin n))) ∧
    ((∀ T : ℝ, 0 < T → ControllableOn A B T) ↔
      ∀ ν ∈ spectrum ℂ (complexify A), LinearIndependent ℂ
        (fun i : jordanLastRows (M⁻¹ * complexify A * M) ν => (M⁻¹ * complexify B) (i : Fin n))) :=
            by
  -- the counts hold for every `μ`; membership in the spectrum is not needed
  have _ := hμ
  have hcard := card_jordanLastRows_eq_finrank_ker (complexify A) M hM hJ μ
  refine ⟨hcard, ?_, rank_fromCols_eq_iff_linearIndependent_jordanLastRows (complexify A) M
      (complexify B) hM hJ
      μ, ?_⟩
  · have h := rank_fromCols_add_card_jordanLastRows hJ μ (M⁻¹ * complexify B)
    have hle := rank_le_card_height
      ((M⁻¹ * complexify B).submatrix (fun i : jordanLastRows (M⁻¹ * complexify A * M) μ => (i :
          Fin n)) id)
    rw [Fintype.card_coe] at hle
    have hL := Finset.card_le_univ (jordanLastRows (M⁻¹ * complexify A * M) μ)
    rw [Fintype.card_fin] at hL
    rw [← hcard]
    omega
  · constructor
    · intro H
      exact (controllableOn_iff_linearIndependent_jordanLastRows A B M hM hJ one_pos).1 (H 1
          one_pos)
    · intro H T hT
      exact (controllableOn_iff_linearIndependent_jordanLastRows A B M hM hJ hT).2 H

/-- Helper (no book label, l13:thm:main): the block diagonal `jordanMatrix μ k h` is in Jordan
form (`IsJordanForm`): its `1`s sit inside the blocks, between equal diagonal entries. -/
lemma isJordanForm_jordanMatrix {q : ℕ} (μ : Fin q → ℂ) (k : Fin q → ℕ)
    (h : ∑ b, k b = n) : IsJordanForm (jordanMatrix μ k (finSigmaFinEquiv.trans (finCongr h))) := by
  set e : (Σ b, Fin (k b)) ≃ Fin n := finSigmaFinEquiv.trans (finCongr h) with he
  have hval : ∀ (b : Fin q) (x y : Fin (k b)),
      ((e ⟨b, y⟩ : Fin n) : ℕ) + x = ((e ⟨b, x⟩ : Fin n) : ℕ) + y := by
    intro b x y
    simp only [he, Equiv.trans_apply, finCongr_apply, Fin.val_cast, finSigmaFinEquiv_apply]
    omega
  have happ : ∀ p p' : Σ b, Fin (k b), jordanMatrix μ k (finSigmaFinEquiv.trans (finCongr h)) (e p)
      (e p') =
      blockDiagonal' (fun b => jordanBlock (k b) (μ b)) p p' := by
    intro p p'
    simp only [jordanMatrix, reindex_apply, submatrix_apply, he, Equiv.symm_apply_apply]
  have hdiag : ∀ (b : Fin q) (x : Fin (k b)), jordanMatrix μ k (finSigmaFinEquiv.trans (finCongr
      h)) (e ⟨b, x⟩) (e ⟨b, x⟩) = μ b := by
    intro b x
    rw [happ, blockDiagonal'_apply_eq]
    simp [jordanBlock]
  refine ⟨fun i j h1 h2 => ?_, fun i j h1 => ?_⟩
  · obtain ⟨⟨b, x⟩, rfl⟩ := e.surjective i
    obtain ⟨⟨b', y⟩, rfl⟩ := e.surjective j
    rw [happ]
    by_cases hb : b = b'
    · subst hb
      rw [blockDiagonal'_apply_eq]
      have hv := hval b x y
      have hxy : x ≠ y := fun hxy => h1 (by rw [hxy])
      have hxy' : (y : ℕ) ≠ (x : ℕ) + 1 := fun hh => h2 (by omega)
      simp [jordanBlock, hxy, hxy']
    · exact blockDiagonal'_apply_ne _ _ _ hb
  · obtain ⟨⟨b, x⟩, rfl⟩ := e.surjective i
    obtain ⟨⟨b', y⟩, rfl⟩ := e.surjective j
    by_cases hb : b = b'
    · subst hb
      right
      have hv := hval b x y
      have hxy' : (y : ℕ) = (x : ℕ) + 1 := by omega
      have hxy : x ≠ y := fun hxy => by rw [hxy] at hxy'; omega
      refine ⟨?_, by rw [hdiag, hdiag]⟩
      rw [happ, blockDiagonal'_apply_eq]
      simp [jordanBlock, hxy, hxy']
    · left
      rw [happ]
      exact blockDiagonal'_apply_ne _ _ _ hb

/-- Helper (no book label, l13:thm:main): every complex square matrix has a Jordan form in the
sense of `IsJordanForm` (from `l04:thm:jordan`). -/
lemma exists_isJordanForm_conj (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ M : Matrix (Fin n) (Fin n) ℂ, IsUnit M.det ∧ IsJordanForm (M⁻¹ * A * M) := by
  have hfin : (spectrum ℂ A).Finite := Matrix.finite_spectrum A
  have := hfin.fintype
  let e := Fintype.equivFin (spectrum ℂ A)
  let lam : Fin (Fintype.card (spectrum ℂ A)) → ℂ := fun i => (e.symm i : ℂ)
  have hlam : Function.Injective lam := Subtype.val_injective.comp e.symm.injective
  have hσ : Set.range lam = spectrum ℂ A := by
    ext z
    constructor
    · rintro ⟨i, rfl⟩; exact (e.symm i).2
    · intro hz; exact ⟨e ⟨z, hz⟩, by simp [lam]⟩
  obtain ⟨q, ev, k, h, M, -, -, hM, -, hJ, -⟩ :=
    jordan_form A lam hlam hσ
  exact ⟨M, hM, hJ ▸ isJordanForm_jordanMatrix _ k h⟩

/-- For any `T > 0`, `(A, B)` is controllable on `[0, T]` (`ControllableOn`) if and only if, for
every Jordan form `J = M⁻¹AM` (over `ℂ`) and every `λ ∈ σ(A)`, the rows of `B̂ = M⁻¹B` at the last
rows of the Jordan blocks of `J` for `λ` (`jordanLastRows`) are linearly independent. This is
condition (vi) of the main controllability theorem.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 13.10. -/
@[blueprint "thm:controllability-tfae-jordan"
  (title := "Controllability through Jordan forms")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $T > 0$, let $A_{\mathbb C}$, $B_{\mathbb C}$ be their complexifications
    (\cref{def:matrix-complexify}) and $\sigma(A)$ the spectrum of $A_{\mathbb C}$. Then
    $(A, B)$ is controllable on $[0, T]$ (\cref{def:controllableOn}) if and only if for every
    invertible $M \in \mathbb{C}^{n\times n}$ such that $J = M^{-1}A_{\mathbb C}M$ is in Jordan
    form (\cref{def:isJordanForm}) and every $\lambda \in \sigma(A)$, the rows of
    $\hat B = M^{-1}B_{\mathbb C}$ indexed by the last rows of the Jordan blocks of $J$ for
    $\lambda$ (\cref{def:jordanLastRows}) are linearly independent over $\mathbb{C}$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~13.10, condition (vi).
  -/)
  (proof := /-- Fix an invertible $M$ with $J = M^{-1}A_{\mathbb C}M$ in Jordan form, and let
    $g$ be the number of Jordan blocks of $J$ for $\lambda$. Then
    \[
    \operatorname{rank}\begin{bmatrix}\lambda I - A_{\mathbb C} & B_{\mathbb C}\end{bmatrix}
    = \operatorname{rank}\begin{bmatrix}\lambda I - J & \hat B\end{bmatrix}
    = (n - g) + \operatorname{rank}\hat B_\lambda ,
    \]
    where $\hat B_\lambda$ is formed by the rows of $\hat B$ at the last rows of the blocks for
    $\lambda$ (Theorem~13.9): multiplying by $M^{-1}$ on the left and $\operatorname{diag}(M, I)$
    on the right does not change the rank, and a vector $\eta$ with
    $\eta^{\mathsf T}(\lambda I - J) = 0$ is supported on those last rows. So the rank is $n$
    exactly when the $g$ rows of $\hat B_\lambda$ are linearly independent, and the rank test
    (Theorem~13.10(v)) gives the equivalence with controllability for this $M$. This proves
    ($\Rightarrow$). For ($\Leftarrow$), a Jordan form $M^{-1}A_{\mathbb C}M$ exists (Jordan
    canonical form, Theorem~4.8), and the condition for that $M$ gives controllability. -/)]
theorem controllability_tfae_jordan (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (T : ℝ) (hT : 0 < T) :
    ControllableOn A B T ↔
      ∀ M : Matrix (Fin n) (Fin n) ℂ, IsUnit M.det → IsJordanForm (M⁻¹ * complexify A * M) →
        ∀ μ ∈ spectrum ℂ (complexify A), LinearIndependent ℂ
          (fun i : jordanLastRows (M⁻¹ * complexify A * M) μ => (M⁻¹ * complexify B) (i : Fin n))
              := by
  constructor
  · intro hc M hM hJ
    exact (controllableOn_iff_linearIndependent_jordanLastRows A B M hM hJ hT).1 hc
  · intro H
    obtain ⟨M, hM, hJ⟩ := exists_isJordanForm_conj (complexify A)
    exact (controllableOn_iff_linearIndependent_jordanLastRows A B M hM hJ hT).2 (H M hM hJ)

/-- The state at time `t₁` of `ẋ = A(t)x + B(t)u` from `x(t₀) = x₀`, by the variation-of-constants
formula `Φ(t₁, t₀)x₀ + ∫_{t₀}^{t₁} Φ(t₁, τ)B(τ)u(τ) dτ`, with `Φ = stm A`. For `A`, `B`, `u`
piecewise continuous it is the value at `t₁` of the solution (Theorem 8.7,
`isLTVForcedSolutionOn_stm_mulVec_add_integral`). ControlLib's `ContinuousLTV.forcedResponse` is
the same formula for operator-valued, continuous `A`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 13.4. -/
@[blueprint "def:ltvFinalState"
  (title := "Final state of a time-varying system")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ and
    $B : \mathbb{R} \to \mathbb{R}^{n\times m}$, with state transition matrix $\Phi$
    (\cref{def:stm}), let $t_0, t_1 \in \mathbb{R}$, $x_0 \in \mathbb{R}^n$ and
    $u : \mathbb{R} \to \mathbb{R}^m$. The \emph{final state} at $t_1$ from $x(t_0) = x_0$ under
    $u$ is
    \[
    x(t_1) = \Phi(t_1, t_0)x_0 + \int_{t_0}^{t_1}\Phi(t_1, \tau)B(\tau)u(\tau)\,d\tau .
    \]
    For $A$, $B$, $u$ piecewise continuous it is the value at $t_1$ of the solution of
    $\dot x = A(t)x + B(t)u$, $x(t_0) = x_0$
    (\cref{thm:isLTVForcedSolutionOn-stm-mulVec-add-integral}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~13.4 and Theorem~8.7.
  -/)]
noncomputable def ltvFinalState (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (t₀ t₁ : ℝ) (x₀ : Fin n → ℝ) (u : ℝ → Fin m → ℝ) :
    Fin n → ℝ :=
  stm A t₁ t₀ *ᵥ x₀ + ∫ τ in t₀..t₁, stm A t₁ τ *ᵥ (B τ *ᵥ u τ)

/-- `ẋ = A(t)x + B(t)u` is controllable on `[t₀, t₁]`: for every `x(t₀)` and every `x(t₁)` some
input piecewise continuous on `[t₀, t₁]` steers the one to the other (`ltvFinalState`). The book's
assumption that `A` and `B` are piecewise continuous is a hypothesis of the theorems, not part of
the definition. The inputs are piecewise continuous, unlike the square-integrable `Admissible`
inputs of the time-invariant `ControllableOn`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 13.4. -/
@[blueprint "def:ltvControllableOn"
  (title := "Controllability of time-varying systems")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$,
    $B : \mathbb{R} \to \mathbb{R}^{n\times m}$ and $t_0, t_1 \in \mathbb{R}$. The system
    $\dot x = A(t)x + B(t)u$ is \emph{controllable on $[t_0, t_1]$} if for all
    $x_0, x_1 \in \mathbb{R}^n$ there is an input $u : \mathbb{R} \to \mathbb{R}^m$, piecewise
    continuous on $[t_0, t_1]$ (\cref{def:isPiecewiseContinuousOn}), whose final state
    (\cref{def:ltvFinalState}) from $x(t_0) = x_0$ is $x_1$:
    \[
    x_1 = \Phi(t_1, t_0)x_0 + \int_{t_0}^{t_1}\Phi(t_1, \tau)B(\tau)u(\tau)\,d\tau .
    \]
    The book assumes $A$ and $B$ piecewise continuous; here that is a hypothesis of each
    theorem.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~13.4.
  -/)]
def LTVControllableOn (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (t₀ t₁ : ℝ) : Prop :=
  ∀ x₀ x₁ : Fin n → ℝ, ∃ u : ℝ → Fin m → ℝ,
    IsPiecewiseContinuousOn (Set.Icc t₀ t₁) u ∧ ltvFinalState A B t₀ t₁ x₀ u = x₁

/-- The controllability Gramian of `ẋ = A(t)x + B(t)u` on `[t₀, t₁]`:
`W_c(t₀, t₁) = ∫_{t₀}^{t₁} Φ(t₁, τ)B(τ)B(τ)ᵀΦ(t₁, τ)ᵀ dτ`, integrated entrywise, with
`Φ = stm A`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 13.5. -/
@[blueprint "def:ltvGramian"
  (title := "Controllability Gramian of a time-varying system")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ and
    $B : \mathbb{R} \to \mathbb{R}^{n\times m}$, with state transition matrix $\Phi$
    (\cref{def:stm}), and $t_0, t_1 \in \mathbb{R}$. The \emph{controllability Gramian} on
    $[t_0, t_1]$ is
    \[
    W_c(t_0, t_1) = \int_{t_0}^{t_1}\Phi(t_1, \tau)B(\tau)B(\tau)^{\mathsf T}
    \Phi(t_1, \tau)^{\mathsf T}\,d\tau \in \mathbb{R}^{n\times n} ,
    \]
    the integral taken entrywise.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~13.5.
  -/)]
noncomputable def ltvGramian (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (t₀ t₁ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∫ τ in t₀..t₁, (stm A t₁ τ * B τ * (B τ)ᵀ * (stm A t₁ τ)ᵀ) i j

open Set in
/-- Helper (no book label, l13:thm:ltv, l14:thm:ltv): for piecewise continuous `u`, `v` on
`[a, b]`: `∫(u - v)ᵀ(u - v) = ∫uᵀu - 2∫vᵀu + ∫vᵀv`. -/
theorem intervalIntegral_dotProduct_sub_self {k : ℕ} {u v : ℝ → Fin k → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hu : IsPiecewiseContinuousOn (Icc a b) u)
    (hv : IsPiecewiseContinuousOn (Icc a b) v) :
    ∫ t in a..b, (u t - v t) ⬝ᵥ (u t - v t) =
      (∫ t in a..b, u t ⬝ᵥ u t) - 2 * (∫ t in a..b, v t ⬝ᵥ u t) + ∫ t in a..b, v t ⬝ᵥ v t := by
  have hp := hu.prodMk hv
  have i1 : IntervalIntegrable (fun t => u t ⬝ᵥ u t) volume a b :=
    hp.intervalIntegrable_comp hab (g := fun q : (Fin k → ℝ) × (Fin k → ℝ) => q.1 ⬝ᵥ q.1)
      (by fun_prop)
  have i2 : IntervalIntegrable (fun t => v t ⬝ᵥ u t) volume a b :=
    hp.intervalIntegrable_comp hab (g := fun q : (Fin k → ℝ) × (Fin k → ℝ) => q.2 ⬝ᵥ q.1)
      (by fun_prop)
  have i3 : IntervalIntegrable (fun t => v t ⬝ᵥ v t) volume a b :=
    hp.intervalIntegrable_comp hab (g := fun q : (Fin k → ℝ) × (Fin k → ℝ) => q.2 ⬝ᵥ q.2)
      (by fun_prop)
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub i1 (i2.const_mul 2),
    ← intervalIntegral.integral_add (i1.sub (i2.const_mul 2)) i3]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm (u t) (v t)]
  ring

open Set in
/-- Helper (no book label, l13:thm:ltv): `τ ↦ (Φ(t₁, τ), B(τ))` is piecewise continuous on
`[t₀, t₁]`. -/
theorem ltv_pwc_pair (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (hA : IsPiecewiseContinuousOn (Icc t₀ t₁) A)
    (hB : IsPiecewiseContinuousOn (Icc t₀ t₁) B) :
    IsPiecewiseContinuousOn (Icc t₀ t₁) (fun τ => (stm A t₁ τ, B τ)) :=
  (isPiecewiseContinuousOn_of_continuousOn
    (stm_snd ordConnected_Icc hA ⟨ht, le_rfl⟩).1).prodMk hB

/-- Helper (no book label, l13:thm:ltv): `vᵀΦBu = (BᵀΦᵀv)ᵀu`. -/
theorem dotProduct_stm_mulVec (Φ : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (v : Fin n → ℝ) (u : Fin m → ℝ) :
    v ⬝ᵥ (Φ *ᵥ (B *ᵥ u)) = (Bᵀ *ᵥ (Φᵀ *ᵥ v)) ⬝ᵥ u := by
  rw [dotProduct_mulVec, dotProduct_mulVec, mulVec_transpose, mulVec_transpose, vecMul_vecMul]

open Set in
/-- Helper (no book label, l13:thm:ltv): `W_c(t₀, t₁)w = ∫_{t₀}^{t₁} Φ(t₁, τ)B(τ)B(τ)ᵀΦ(t₁, τ)ᵀw dτ`
(`𝓛_r𝓛_r^* = W_c`). -/
theorem ltvGramian_mulVec (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (hA : IsPiecewiseContinuousOn (Icc t₀ t₁) A)
    (hB : IsPiecewiseContinuousOn (Icc t₀ t₁) B) (w : Fin n → ℝ) :
    ltvGramian A B t₀ t₁ *ᵥ w =
      ∫ τ in t₀..t₁, stm A t₁ τ *ᵥ (B τ *ᵥ ((B τ)ᵀ *ᵥ ((stm A t₁ τ)ᵀ *ᵥ w))) := by
  have hp := ltv_pwc_pair A B ht hA hB
  ext i
  have hM : ∀ j, IntervalIntegrable
      (fun τ => (stm A t₁ τ * B τ * (B τ)ᵀ * (stm A t₁ τ)ᵀ) i j) volume t₀ t₁ := fun j =>
    hp.intervalIntegrable_comp ht
      (g := fun q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ =>
        (q.1 * q.2 * q.2ᵀ * q.1ᵀ) i j) (by fun_prop)
  calc (ltvGramian A B t₀ t₁ *ᵥ w) i
      = ∑ j, (∫ τ in t₀..t₁, (stm A t₁ τ * B τ * (B τ)ᵀ * (stm A t₁ τ)ᵀ) i j) * w j := rfl
    _ = ∫ τ in t₀..t₁, ∑ j, (stm A t₁ τ * B τ * (B τ)ᵀ * (stm A t₁ τ)ᵀ) i j * w j := by
      rw [intervalIntegral.integral_finsetSum fun j _ => (hM j).mul_const (w j)]
      simp only [intervalIntegral.integral_mul_const]
    _ = _ := by
      rw [intervalIntegral_eval (fun i => hp.intervalIntegrable_comp ht
        (g := fun q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ =>
          (q.1 *ᵥ (q.2 *ᵥ (q.2ᵀ *ᵥ (q.1ᵀ *ᵥ w)))) i) (by fun_prop))]
      refine intervalIntegral.integral_congr fun τ _ => ?_
      simp only [mulVec_mulVec, Matrix.mul_assoc]
      rfl

open Set in
/-- Helper (no book label, l13:thm:ltv): `vᵀ𝓛_r(u) = ∫ (𝓛_r^*v)(τ)ᵀu(τ) dτ`, with
`(𝓛_r^*v)(τ) = B(τ)ᵀΦ(t₁, τ)ᵀv`. -/
theorem ltv_dotProduct_integral (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hA : IsPiecewiseContinuousOn (Icc t₀ t₁) A) (hB : IsPiecewiseContinuousOn (Icc t₀ t₁) B)
    {u : ℝ → Fin m → ℝ} (hu : IsPiecewiseContinuousOn (Icc t₀ t₁) u) (v : Fin n → ℝ) :
    v ⬝ᵥ (∫ τ in t₀..t₁, stm A t₁ τ *ᵥ (B τ *ᵥ u τ)) =
      ∫ τ in t₀..t₁, ((B τ)ᵀ *ᵥ ((stm A t₁ τ)ᵀ *ᵥ v)) ⬝ᵥ u τ := by
  have hp := (ltv_pwc_pair A B ht hA hB).prodMk hu
  rw [dotProduct_intervalIntegral v (hp.intervalIntegrable_vec ht
    (g := fun q : (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ) × (Fin m → ℝ) =>
      q.1.1 *ᵥ (q.1.2 *ᵥ q.2)) (by fun_prop))]
  exact intervalIntegral.integral_congr fun τ _ => dotProduct_stm_mulVec _ _ _ _

open Set in
/-- Helper (no book label, l13:thm:ltv): if `W_c(t₀, t₁)` is invertible, the input
`u⋆(t) = B(t)ᵀΦ(t₁, t)ᵀW_c⁻¹(x₁ - Φ(t₁, t₀)x₀)` is piecewise continuous and steers `x₀` to `x₁`. -/
theorem ltv_uStar_spec (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (hA : IsPiecewiseContinuousOn (Icc t₀ t₁) A)
    (hB : IsPiecewiseContinuousOn (Icc t₀ t₁) B) (hW : IsUnit (ltvGramian A B t₀ t₁).det)
    (x₀ x₁ : Fin n → ℝ) :
    IsPiecewiseContinuousOn (Icc t₀ t₁) (fun t => (B t)ᵀ *ᵥ ((stm A t₁ t)ᵀ *ᵥ
      ((ltvGramian A B t₀ t₁)⁻¹ *ᵥ (x₁ - stm A t₁ t₀ *ᵥ x₀)))) ∧
    ltvFinalState A B t₀ t₁ x₀ (fun t => (B t)ᵀ *ᵥ ((stm A t₁ t)ᵀ *ᵥ
      ((ltvGramian A B t₀ t₁)⁻¹ *ᵥ (x₁ - stm A t₁ t₀ *ᵥ x₀)))) = x₁ := by
  refine ⟨(ltv_pwc_pair A B ht hA hB).comp
    (g := fun q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ => q.2ᵀ *ᵥ (q.1ᵀ *ᵥ
      ((ltvGramian A B t₀ t₁)⁻¹ *ᵥ (x₁ - stm A t₁ t₀ *ᵥ x₀)))) (by fun_prop), ?_⟩
  rw [ltvFinalState, ← ltvGramian_mulVec A B ht hA hB, mulVec_mulVec, mul_nonsing_inv _ hW,
    one_mulVec]
  abel

open Set in
/-- Helper (no book label, l13:thm:ltv): for every piecewise continuous input `u` steering `x₀` to
`x₁`, `∫ (B(t)ᵀΦ(t₁, t)ᵀw)ᵀu(t) dt = (x₁ - Φ(t₁, t₀)x₀)ᵀw`. -/
theorem ltv_uStar_dot (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (hA : IsPiecewiseContinuousOn (Icc t₀ t₁) A)
    (hB : IsPiecewiseContinuousOn (Icc t₀ t₁) B) (x₀ x₁ w : Fin n → ℝ)
    {u : ℝ → Fin m → ℝ} (hu : IsPiecewiseContinuousOn (Icc t₀ t₁) u)
    (hux : ltvFinalState A B t₀ t₁ x₀ u = x₁) :
    ∫ t in t₀..t₁, ((B t)ᵀ *ᵥ ((stm A t₁ t)ᵀ *ᵥ w)) ⬝ᵥ u t =
      (x₁ - stm A t₁ t₀ *ᵥ x₀) ⬝ᵥ w := by
  rw [← ltv_dotProduct_integral A B ht hA hB hu w, dotProduct_comm, ← hux, ltvFinalState,
    add_sub_cancel_left]

/-- Let `A(·)`, `B(·)` be piecewise continuous on `[t₀, t₁]`, `t₀ < t₁`. Then
`ẋ = A(t)x + B(t)u` is controllable on `[t₀, t₁]` (`LTVControllableOn`) if and only if the
controllability Gramian `W_c(t₀, t₁)` (`ltvGramian`) is invertible.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 13.5. -/
@[blueprint "thm:ltvControllableOn-iff-ltvGramian"
  (title := "Gramian test for time-varying systems")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ and
    $B : \mathbb{R} \to \mathbb{R}^{n\times m}$ be piecewise continuous on $[t_0, t_1]$
    (\cref{def:isPiecewiseContinuousOn}), $t_0 < t_1$. Then $\dot x = A(t)x + B(t)u$ is
    controllable on $[t_0, t_1]$ (\cref{def:ltvControllableOn}) if and only if the
    controllability Gramian $W_c(t_0, t_1)$ (\cref{def:ltvGramian}) is invertible.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~13.5.
  -/)
  (proof := /-- ($\Leftarrow$) For any $x_0$, $x_1$ the input
    $u^\star(t) = B(t)^{\mathsf T}\Phi(t_1, t)^{\mathsf T} W_c(t_0, t_1)^{-1}
    \bigl(x_1 - \Phi(t_1, t_0)x_0\bigr)$ is piecewise continuous and steers $x_0$ to $x_1$:
    the integral in the final state is $W_c(t_0, t_1)W_c(t_0, t_1)^{-1}(x_1 - \Phi(t_1, t_0)x_0)$.

    ($\Rightarrow$) Suppose $W_c(t_0, t_1)v = 0$ with $v \ne 0$. The function
    $g(\tau) = B(\tau)^{\mathsf T}\Phi(t_1, \tau)^{\mathsf T} v$ is piecewise continuous on
    $[t_0, t_1]$ and $\int_{t_0}^{t_1} g(\tau)^{\mathsf T} g(\tau)\,d\tau
    = v^{\mathsf T} W_c(t_0, t_1)v = 0$, so $g = 0$ on $[t_0, t_1]$ outside finitely many
    points. By controllability some piecewise continuous $u$ steers $0$ to $v$, so
    $v = \int_{t_0}^{t_1}\Phi(t_1, \tau)B(\tau)u(\tau)\,d\tau$ and
    \[
    v^{\mathsf T} v = \int_{t_0}^{t_1} g(\tau)^{\mathsf T} u(\tau)\,d\tau = 0 ,
    \]
    a contradiction. -/)]
theorem ltvControllableOn_iff_ltvGramian (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (hA : IsPiecewiseContinuousOn (Set.Icc t₀ t₁) A)
    (hB : IsPiecewiseContinuousOn (Set.Icc t₀ t₁) B) :
    LTVControllableOn A B t₀ t₁ ↔ IsUnit (ltvGramian A B t₀ t₁).det := by
  constructor
  · intro hc
    by_contra hW
    have hdet : (ltvGramian A B t₀ t₁).det = 0 := by
      rwa [isUnit_iff_ne_zero, not_not] at hW
    obtain ⟨v, hv, hWv⟩ := exists_mulVec_eq_zero_iff.2 hdet
    obtain ⟨u, hu, hux⟩ := hc 0 v
    set g : ℝ → Fin m → ℝ := fun τ => (B τ)ᵀ *ᵥ ((stm A t₁ τ)ᵀ *ᵥ v) with hgdef
    have hg : IsPiecewiseContinuousOn (Set.Icc t₀ t₁) g := (ltv_pwc_pair A B ht.le hA hB).comp
      (g := fun q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ => q.2ᵀ *ᵥ (q.1ᵀ *ᵥ v))
      (by fun_prop)
    have h1 : ∫ τ in t₀..t₁, g τ ⬝ᵥ g τ = 0 := by
      rw [← ltv_dotProduct_integral A B ht.le hA hB hg v, ← ltvGramian_mulVec A B ht.le hA hB,
        hWv, dotProduct_zero]
    obtain ⟨S, hS⟩ := (hg.comp (g := fun x : Fin m → ℝ => x ⬝ᵥ x)
      (by fun_prop)).eq_zero_of_integral_eq_zero ht
      (fun t _ => dotProduct_self_nonneg' (g t)) h1
    have hL : ∫ τ in t₀..t₁, stm A t₁ τ *ᵥ (B τ *ᵥ u τ) = v := by
      simpa [ltvFinalState] using hux
    have h2 : v ⬝ᵥ v = 0 := by
      conv_lhs => arg 2; rw [← hL]
      rw [ltv_dotProduct_integral A B ht.le hA hB hu v]
      refine intervalIntegral_eq_zero_of_eq_zero_off_finset ht.le S fun t htI htS => ?_
      have := dotProduct_self_eq_zero.1 (hS t htI htS)
      simp only [hgdef] at this
      rw [this, zero_dotProduct]
    exact hv (dotProduct_self_eq_zero.1 h2)
  · intro hW x₀ x₁
    exact ⟨_, ltv_uStar_spec A B ht.le hA hB hW x₀ x₁⟩

/-- `l13:thm:ltv` (part: minimum energy) If the system is controllable on `[t₀, t₁]`, then with
`z = x(t₁) - Φ(t₁, t₀)x(t₀)` the input `u⋆(t) = B(t)ᵀΦ(t₁, t)ᵀW_c(t₀, t₁)⁻¹z` (`t₀ ≤ t ≤ t₁`) is
piecewise continuous on `[t₀, t₁]`, transfers `x(t₀)` to `x(t₁)`, has energy `zᵀW_c(t₀, t₁)⁻¹z`,
and every piecewise continuous input that transfers `x(t₀)` to `x(t₁)` uses at least as much
energy.
DECISION: energy `∫_{t₀}^{t₁} u(t)ᵀu(t) dt` (a dot product); "the minimum-energy input" is stated
as in `minEnergy` (l13:thm:minenergy): `u⋆` is admissible, steers, and no admissible steering input
uses less energy. -/
private theorem ltv_minEnergy (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) (hA : IsPiecewiseContinuousOn (Set.Icc t₀ t₁) A)
    (hB : IsPiecewiseContinuousOn (Set.Icc t₀ t₁) B) (hc : LTVControllableOn A B t₀ t₁)
    (x₀ x₁ : Fin n → ℝ) :
    let W := ltvGramian A B t₀ t₁
    let z := x₁ - stm A t₁ t₀ *ᵥ x₀
    let uStar : ℝ → Fin m → ℝ := fun t => (B t)ᵀ *ᵥ ((stm A t₁ t)ᵀ *ᵥ (W⁻¹ *ᵥ z))
    let E : (ℝ → Fin m → ℝ) → ℝ := fun u => ∫ t in t₀..t₁, u t ⬝ᵥ u t
    IsPiecewiseContinuousOn (Set.Icc t₀ t₁) uStar ∧ ltvFinalState A B t₀ t₁ x₀ uStar = x₁ ∧
      E uStar = z ⬝ᵥ (W⁻¹ *ᵥ z) ∧
      ∀ u : ℝ → Fin m → ℝ, IsPiecewiseContinuousOn (Set.Icc t₀ t₁) u →
        ltvFinalState A B t₀ t₁ x₀ u = x₁ → E uStar ≤ E u := by
  intro W z uStar E
  have hW := (ltvControllableOn_iff_ltvGramian A B ht hA hB).1 hc
  obtain ⟨hpc, hfs⟩ := ltv_uStar_spec A B ht.le hA hB hW x₀ x₁
  have key : ∀ u, IsPiecewiseContinuousOn (Set.Icc t₀ t₁) u →
      ltvFinalState A B t₀ t₁ x₀ u = x₁ → ∫ t in t₀..t₁, uStar t ⬝ᵥ u t = z ⬝ᵥ (W⁻¹ *ᵥ z) :=
    fun u hu hux => ltv_uStar_dot A B ht.le hA hB x₀ x₁ _ hu hux
  have hE : E uStar = z ⬝ᵥ (W⁻¹ *ᵥ z) := key uStar hpc hfs
  refine ⟨hpc, hfs, hE, fun u hu hux => ?_⟩
  have hnn : 0 ≤ ∫ t in t₀..t₁, (u t - uStar t) ⬝ᵥ (u t - uStar t) :=
    intervalIntegral.integral_nonneg ht.le fun t _ => dotProduct_self_nonneg' _
  rw [intervalIntegral_dotProduct_sub_self ht.le hu hpc, key u hu hux] at hnn
  change 0 ≤ E u - 2 * (z ⬝ᵥ (W⁻¹ *ᵥ z)) + E uStar at hnn
  linarith

/-- Under the hypotheses of `ltv_minEnergy_energy_le`, an input piecewise continuous on
`[t₀, t₁]` that transfers `x(t₀) = x₀` to `x(t₁) = x₁` with the same energy as
`u⋆(t) = B(t)ᵀΦ(t₁, t)ᵀW_c(t₀, t₁)⁻¹z`, `z = x₁ - Φ(t₁, t₀)x₀`, equals `u⋆` on `[t₀, t₁]` except
at finitely many points.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 13.5. -/
@[blueprint "thm:ltv-minEnergy-unique"
  (title := "The minimum-energy input of a time-varying system is unique")
  (latexEnv := "lemma")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ and
    $B : \mathbb{R} \to \mathbb{R}^{n\times m}$ be piecewise continuous on $[t_0, t_1]$
    (\cref{def:isPiecewiseContinuousOn}), $t_0 < t_1$, let $\Phi$ be the state transition matrix
    of $A$ (\cref{def:stm}) and $W = W_c(t_0, t_1)$ the controllability Gramian
    (\cref{def:ltvGramian}), and suppose $\dot x = A(t)x + B(t)u$ is controllable on
    $[t_0, t_1]$ (\cref{def:ltvControllableOn}). For $x_0, x_1 \in \mathbb{R}^n$ let
    $z = x_1 - \Phi(t_1, t_0)x_0$,
    $u^\star(t) = B(t)^{\mathsf T}\Phi(t_1, t)^{\mathsf T} W^{-1} z$ and
    $E(u) = \int_{t_0}^{t_1} u(t)^{\mathsf T} u(t)\,dt$. If $u$ is piecewise continuous on
    $[t_0, t_1]$, its final state from $x(t_0) = x_0$ (\cref{def:ltvFinalState}) is $x_1$, and
    $E(u) = E(u^\star)$, then there is a finite set $S \subset \mathbb{R}$ with
    $u(t) = u^\star(t)$ for every $t \in [t_0, t_1] \setminus S$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~13.5.
  -/)
  (proof := /-- As in \cref{thm:ltv-minEnergy-energy-le},
    \[
    \int_{t_0}^{t_1}\bigl(u(t) - u^\star(t)\bigr)^{\mathsf T}\bigl(u(t) - u^\star(t)\bigr)\,dt
    = E(u) - 2z^{\mathsf T} W^{-1} z + E(u^\star) = 0 ,
    \]
    using $E(u) = E(u^\star) = z^{\mathsf T} W^{-1} z$ (\cref{thm:ltv-minEnergy-energy-eq}). The
    integrand is nonnegative and piecewise continuous on $[t_0, t_1]$, so it vanishes there
    outside finitely many points, and there $u(t) = u^\star(t)$. -/)]
theorem ltv_minEnergy_unique (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (hA : IsPiecewiseContinuousOn (Set.Icc t₀ t₁) A)
    (hB : IsPiecewiseContinuousOn (Set.Icc t₀ t₁) B) (hc : LTVControllableOn A B t₀ t₁)
    (x₀ x₁ : Fin n → ℝ) :
    let W := ltvGramian A B t₀ t₁
    let z := x₁ - stm A t₁ t₀ *ᵥ x₀
    let uStar : ℝ → Fin m → ℝ := fun t => (B t)ᵀ *ᵥ ((stm A t₁ t)ᵀ *ᵥ (W⁻¹ *ᵥ z))
    let E : (ℝ → Fin m → ℝ) → ℝ := fun u => ∫ t in t₀..t₁, u t ⬝ᵥ u t
    ∀ u : ℝ → Fin m → ℝ, IsPiecewiseContinuousOn (Set.Icc t₀ t₁) u →
      ltvFinalState A B t₀ t₁ x₀ u = x₁ → E u = E uStar →
        ∃ S : Finset ℝ, ∀ t ∈ Set.Icc t₀ t₁, t ∉ S → u t = uStar t := by
  intro W z uStar E u hu hux hEu
  obtain ⟨hpc, hfs, hE, -⟩ := ltv_minEnergy A B ht hA hB hc x₀ x₁
  have h0 : ∫ t in t₀..t₁, (u t - uStar t) ⬝ᵥ (u t - uStar t) = 0 := by
    rw [intervalIntegral_dotProduct_sub_self ht.le hu hpc,
      ltv_uStar_dot A B ht.le hA hB x₀ x₁ _ hu hux]
    change E u - 2 * (z ⬝ᵥ (W⁻¹ *ᵥ z)) + E uStar = 0
    have hE' : E uStar = z ⬝ᵥ (W⁻¹ *ᵥ z) := hE
    rw [hEu, hE']; ring
  obtain ⟨S, hS⟩ := ((hu.prodMk hpc).comp (g := fun q : (Fin m → ℝ) × (Fin m → ℝ) =>
    (q.1 - q.2) ⬝ᵥ (q.1 - q.2)) (by fun_prop)).eq_zero_of_integral_eq_zero ht
    (fun t _ => dotProduct_self_nonneg' _) h0
  exact ⟨S, fun t htI htS => sub_eq_zero.1 (dotProduct_self_eq_zero.1 (hS t htI htS))⟩

end S9

/-! ## From `Structure/CanonicalForms.lean` -/

section S10

open Matrix MeasureTheory intervalIntegral Filter Topology ProbabilityTheory
open scoped Matrix
variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The input matrix `B_c = (0, …, 0, β₀)ᵀ` of the controllable canonical (companion) form. It is
the `B` of ControlLib's `ContinuousLTI.companion α β₀`, by the same formula.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 13.7. -/
@[blueprint "def:ccfB"
  (title := "Input matrix of the companion form")
  (statement := /-- For $\beta_0 \in \mathbb{R}$,
    \[
    B_c = \begin{bmatrix}0\\ \vdots\\ 0\\ \beta_0\end{bmatrix} \in \mathbb{R}^{n\times 1} ,
    \]
    the input matrix of the companion form \cref{def:continuousLTI-companion}, whose state
    matrix is the companion matrix (\cref{def:matrix-companion}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~13.7 and Theorem~5.1.
  -/)]
def ccfB (β₀ : ℝ) : Matrix (Fin n) (Fin 1) ℝ :=
  Matrix.of fun i _ => if (i : ℕ) + 1 = n then β₀ else 0

/-- Helper: the columns `A_cᵏB_c` of the companion form vanish above the anti-diagonal and
equal `β₀` on it. -/
lemma ccf_pow_mul_apply (α : Fin n → ℝ) (β₀ : ℝ) (k : ℕ) (i : Fin n)
    (hi : (i : ℕ) + k + 1 ≤ n) :
    ((Matrix.companion α) ^ k * (ccfB β₀ : Matrix (Fin n) (Fin 1) ℝ)) i 0 =
      if (i : ℕ) + k + 1 = n then β₀ else 0 := by
  induction k generalizing i with
  | zero => simp [ccfB]
  | succ k ih =>
    have hi1 : (i : ℕ) + 1 < n := by omega
    rw [pow_succ', Matrix.mul_assoc, Matrix.mul_apply,
      Finset.sum_eq_single ⟨(i : ℕ) + 1, hi1⟩]
    · rw [ih ⟨(i : ℕ) + 1, hi1⟩ (by simp only; omega)]
      simp only [Matrix.companion, of_apply, show (i : ℕ) + 1 ≠ n by omega, ite_false, ite_true,
          one_mul]
      congr 1
      simp only [eq_iff_iff]
      omega
    · intro j _ hj
      have : (j : ℕ) ≠ (i : ℕ) + 1 := fun h => hj (Fin.ext h)
      simp [Matrix.companion, show (i : ℕ) + 1 ≠ n by omega, this]
    · simp

/-- `l13:pro:companion` The controllable canonical form `(A_c, B_c)` (`Matrix.companion`,
`ccfB`) with `β₀ ≠ 0` is controllable for every choice of `α₀, …, α_{n-1}`, and
`det 𝒞(A_c, B_c) = (-1)^{n(n-1)/2} β₀ⁿ`.
DECISION: `𝒞` (single input) is made square by reindexing columns `(k, 0) ↦ k`. -/
private theorem companion_controllable (α : Fin n → ℝ) (β₀ : ℝ) (hβ : β₀ ≠ 0) :
    (∀ T : ℝ, 0 < T → ControllableOn (Matrix.companion α) (ccfB β₀) T) ∧
    ((controllabilityMatrix (Matrix.companion α) (ccfB β₀)).submatrix id (fun k : Fin n => (k, (0 :
        Fin 1)))).det =
      (-1) ^ (n * (n - 1) / 2) * β₀ ^ n := by
  set M := (controllabilityMatrix (Matrix.companion α) (ccfB β₀)).submatrix id (fun k : Fin n =>
      (k, (0 : Fin 1)))
  have hM : ∀ i k : Fin n,
      M i k = ((Matrix.companion α) ^ (k : ℕ) * (ccfB β₀ : Matrix (Fin n) (Fin 1) ℝ)) i 0 := fun _
          _ => rfl
  set M' := M.submatrix id Fin.revPerm
  have hMM : M = M'.submatrix id Fin.revPerm := by
    ext i k; simp [M', Fin.revPerm_apply]
  have hlow : M'.IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    simp only [M', submatrix_apply, id, Fin.revPerm_apply, hM, Fin.val_rev]
    rw [ccf_pow_mul_apply α β₀ _ i (by omega), ite_eq_right (by omega)]
  have hdiag : ∀ i : Fin n, M' i i = β₀ := by
    intro i
    simp only [M', submatrix_apply, id, Fin.revPerm_apply, hM, Fin.val_rev]
    rw [ccf_pow_mul_apply α β₀ _ i (by omega), ite_eq_left (by omega)]
  have hdet : M.det = (-1) ^ (n * (n - 1) / 2) * β₀ ^ n := by
    rw [hMM, det_permute', det_of_isLowerTriangular _ hlow, sign_revPerm,
      Finset.prod_congr rfl fun i _ => hdiag i, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    push_cast
    ring
  refine ⟨fun T hT => (controllableOn_iff_det_ctrb _ _ hT).mpr ?_, hdet⟩
  rw [hdet]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hβ)

end S10

/-! ## From `OptimalControl/LQRContinuous.lean` -/

section S12

open Matrix MeasureTheory intervalIntegral Filter Topology Set
open scoped Matrix
variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Helper (no book label, l22:thm:finite): a nonnegative integrand with zero integral over
`[a, b]` vanishes at each of its points of continuity. -/
lemma eq_zero_of_integral_eq_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf0 : ∀ s ∈ Icc a b, 0 ≤ f s) (hfi : IntervalIntegrable f volume a b)
    (hint : ∫ s in a..b, f s = 0) {r : ℝ} (hr : r ∈ Icc a b)
    (hc : ContinuousWithinAt f (Icc a b) r) : f r = 0 := by
  by_contra hne
  have hpos : 0 < f r := lt_of_le_of_ne (hf0 r hr) (Ne.symm hne)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp hc (f r / 2) (half_pos hpos)
  set c := max a (r - δ / 2)
  set d := min b (r + δ / 2)
  have hcd : c < d := by
    rcases lt_or_eq_of_le hr.2 with h | h
    · exact max_lt (lt_min hab (by linarith [hr.1])) (lt_min (by linarith) (by linarith))
    · exact max_lt (lt_min hab (by linarith)) (lt_min (by linarith [hr.1, h]) (by linarith))
  have hac : a ≤ c := le_max_left _ _
  have hdb : d ≤ b := min_le_left _ _
  have hsub : Icc c d ⊆ Icc a b := Icc_subset_Icc hac hdb
  have hpos' : 0 < ∫ s in c..d, f s := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      (hfi.mono_set (by rw [uIcc_of_le hcd.le, uIcc_of_le hab.le]; exact hsub))
      (fun s hs => ?_) hcd
    have hsI : s ∈ Icc a b := hsub (Ioo_subset_Icc_self hs)
    have hd : dist s r < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hs.1, hs.2, le_max_right a (r - δ / 2), min_le_right b (r + δ / 2)]
    have := hball hsI hd
    rw [Real.dist_eq, abs_lt] at this
    linarith [this.1]
  have hle : (∫ s in c..d, f s) ≤ ∫ s in a..b, f s :=
    intervalIntegral.integral_mono_interval hac hcd.le hdb
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => hf0 s (Ioc_subset_Icc_self hs)) hfi
  linarith

end S12

section PartsA

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix

variable {n m p : ℕ}
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-! ## The chapter 13 results, one theorem per part

Each theorem below is one part of one of George's results above, stated as he states it and
proved from it. -/

-- The minimum-energy input is admissible
/-- If `ẋ = Ax + Bu` is controllable on `[0, T]`, `T > 0`, the minimum-energy input
`u⋆(t) = Bᵀe^{Aᵀ(T-t)}W_c(0, T)⁻¹z` with `z = x₁ - e^{AT}x₀` is admissible: it is
square-integrable on `(0, T]`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 13.3. -/
@[blueprint "thm:admissible-minEnergyInput"
  (title := "The minimum-energy input is admissible")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $T > 0$, and let $\dot x = Ax + Bu$ be controllable on $[0, T]$
    (\cref{def:controllableOn}). For $x_0, x_1 \in \mathbb{R}^n$ let $z = x_1 - e^{AT}x_0$.
    Then the minimum-energy input (\cref{def:minEnergyInput})
    \[
    u^\star(t) = B^{\mathsf{T}} e^{A^{\mathsf{T}}(T-t)}\,W_c(0, T)^{-1}z
    \]
    is admissible (\cref{def:admissible}): it is square-integrable on $(0, T]$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~13.3.
  -/)
  (proof := /-- The map $t \mapsto e^{A^{\mathsf{T}}(T-t)}$ is continuous, so $u^\star$ is
    continuous. A continuous function is bounded on the compact interval $[0, T]$, hence
    square-integrable on $(0, T]$. -/)]
theorem admissible_minEnergyInput {m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {T : ℝ} (hT : 0 < T) (hc : ControllableOn A B T)
    (x₀ x₁ : Fin n → ℝ) :
    Admissible T (minEnergyInput A B T (x₁ - NormedSpace.exp (T • A) *ᵥ x₀)) :=
  (minEnergy A B hT hc x₀ x₁).1

-- The minimum-energy input uses the least energy
/-- If `ẋ = Ax + Bu` is controllable on `[0, T]`, `T > 0`, every admissible input `u` that
steers `x₀` to `x₁` in time `T` uses at least the energy of the minimum-energy input
`u⋆(t) = Bᵀe^{Aᵀ(T-t)}W_c(0, T)⁻¹z`, `z = x₁ - e^{AT}x₀`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 13.3. -/
@[blueprint "thm:energy-minEnergyInput-le"
  (title := "Minimum-energy input")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $T > 0$, and let $\dot x = Ax + Bu$ be controllable on $[0, T]$
    (\cref{def:controllableOn}). Let $x_0, x_1 \in \mathbb{R}^n$, $z = x_1 - e^{AT}x_0$ and
    $u^\star(t) = B^{\mathsf{T}} e^{A^{\mathsf{T}}(T-t)}\,W_c(0, T)^{-1}z$
    (\cref{def:minEnergyInput}). If $u$ is admissible (\cref{def:admissible}) and its final
    state (\cref{def:finalState}) is
    $e^{AT}x_0 + \int_0^T e^{A(T-\tau)}Bu(\tau)\,d\tau = x_1$, then
    \[
    \int_0^T u^\star(t)^{\mathsf{T}} u^\star(t)\,dt \le \int_0^T u(t)^{\mathsf{T}} u(t)\,dt ,
    \]
    the energies of \cref{def:energy}.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~13.3.
  -/)
  (proof := /-- Both $u$ and $u^\star$ steer $x_0$ to $x_1$
    (\cref{thm:finalState-steer}), so $d = u - u^\star$ satisfies
    $\int_0^T e^{A(T-\tau)}Bd(\tau)\,d\tau = 0$. With $w = W_c(0, T)^{-1}z$,
    \[
    \int_0^T u^\star(t)^{\mathsf{T}} d(t)\,dt
    = w^{\mathsf{T}}\int_0^T e^{A(T-t)}Bd(t)\,dt = 0 ,
    \]
    so the energy of $u = u^\star + d$ is the energy of $u^\star$ plus the energy of $d$, which
    is nonnegative. -/)]
theorem energy_minEnergyInput_le {m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {T : ℝ} (hT : 0 < T) (hc : ControllableOn A B T)
    (x₀ x₁ : Fin n → ℝ) (u : ℝ → Fin m → ℝ) (hu : Admissible T u)
    (hux : finalState A B T x₀ u = x₁) :
    energy T (minEnergyInput A B T (x₁ - NormedSpace.exp (T • A) *ᵥ x₀)) ≤ energy T u :=
  (minEnergy A B hT hc x₀ x₁).2.2.2 u hu hux

-- PBH eigenvector test
/-- For `T > 0`, `ẋ = Ax + Bu` is not controllable on `[0, T]` iff some nonzero complex left
eigenvector `η` of `A` (`ηᵀA = μηᵀ`) satisfies `ηᵀB = 0`. ControlLib's algebraic version, for
complex `A` and `B` and observability, is `not_isObservable_implies_hautus_failure` with
`hautus_failure_implies_not_isObservable`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 13.7. -/
@[blueprint "thm:not-controllableOn-iff-exists-left-eigenvector"
  (title := "PBH eigenvector test")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $T > 0$. The system $\dot x = Ax + Bu$ is \emph{not} controllable on $[0, T]$
    (\cref{def:controllableOn}) if and only if there are a nonzero $\eta \in \mathbb{C}^n$ and
    $\mu \in \mathbb{C}$ with
    \[
    \eta^{\mathsf{T}} A = \mu\eta^{\mathsf{T}} \qquad\text{and}\qquad \eta^{\mathsf{T}} B = 0 ,
    \]
    $A$ and $B$ read as complex matrices (\cref{def:matrix-complexify}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~13.7.
  -/)
  (proof := /-- ($\Leftarrow$) $\eta^{\mathsf{T}} A^kB = \mu^k\eta^{\mathsf{T}} B = 0$ for every
    $k$, so the real and imaginary parts of $\eta$ are real vectors $x$ with
    $x^{\mathsf{T}} A^kB = 0$ for all $k$, at least one of them nonzero; by the Kalman rank
    condition (\cref{thm:controllableOn-iff-rank-ctrb}) the system is not controllable.
    ($\Rightarrow$) If the system is not controllable there is a real $x \ne 0$ with
    $x^{\mathsf{T}} A^kB = 0$ for all $k$. The subspace
    $\mathcal V = \{\eta \in \mathbb{C}^n : \eta^{\mathsf{T}} A^kB = 0 \text{ for all } k\}$ is
    nonzero and invariant under $A^{\mathsf{T}}$, so $A^{\mathsf{T}}$ restricted to
    $\mathcal V$ has an eigenvector $\eta$: a left eigenvector of $A$ with
    $\eta^{\mathsf{T}} B = 0$. -/)]
theorem not_controllableOn_iff_exists_left_eigenvector {m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {T : ℝ} (hT : 0 < T) :
    ¬ ControllableOn A B T ↔
      ∃ η ≠ 0, ∃ μ : ℂ, η ᵥ* complexify A = μ • η ∧ η ᵥ* complexify B = 0 :=
  (not_controllableOn_iff_exists_left_eigvec A B hT).trans
    ⟨fun ⟨η, μ, h0, hA, hB⟩ => ⟨η, h0, μ, hA, hB⟩, fun ⟨η, h0, μ, hA, hB⟩ => ⟨η, μ, h0, hA, hB⟩⟩

-- The orthogonal complement of the reachable set is the null space of the Gramian
/-- For `T > 0`, the vectors orthogonal to every state `𝓛_r u` reached from the origin by an
admissible input form the null space `𝒩(W_c(0, T))` of the Gramian.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 13.2. -/
@[blueprint "thm:orthogonal-reachOp-image-eq-ker-gramian"
  (title := "The orthogonal complement of the reachable set")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $T > 0$, and let
    $\mathcal R_T = \{\mathcal L_r u : u \text{ admissible}\}$ be the set of states reachable
    from the origin at time $T$ (\cref{def:reachOp}, \cref{def:admissible}). Then
    \[
    \{\, z \in \mathbb{R}^n : x^{\mathsf{T}} z = 0 \text{ for every } x \in \mathcal R_T \,\}
    = \mathcal N\bigl(W_c(0, T)\bigr)
    \]
    (\cref{def:gramian}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~13.2.
  -/)
  (proof := /-- By \cref{thm:reachOp-image-eq}, $\mathcal R_T = \mathcal R(W_c(0, T))$. For the
    symmetric matrix $W = W_c(0, T)$, $\mathcal R(W)^\perp = \mathcal N(W^{\mathsf{T}}) =
    \mathcal N(W)$. -/)]
theorem orthogonal_reachOp_image_eq_ker_gramian {m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (T : ℝ) (hT : 0 < T) :
    {z : Fin n → ℝ | ∀ x ∈ {x : Fin n → ℝ | ∃ u, Admissible T u ∧ reachOp A B T u = x},
      x ⬝ᵥ z = 0} = (LinearMap.ker (gramian A B T).mulVecLin : Set (Fin n → ℝ)) :=
  (gramian_test_parts A B T hT).2.2.1

-- The null space of the Gramian is that of 𝒞ᵀ
/-- For `T > 0`, the null space of the Gramian `W_c(0, T)` is the null space of `𝒞(A, B)ᵀ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 13.1. -/
@[blueprint "thm:ker-gramian-eq-ker-transpose-controllabilityMatrix"
  (title := "The null space of the Gramian")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $B \in \mathbb{R}^{n\times m}$. For
    every $T > 0$,
    \[
    \mathcal N\bigl(W_c(0, T)\bigr) = \mathcal N\bigl(\mathcal C(A, B)^{\mathsf{T}}\bigr)
    \]
    (\cref{def:gramian}, \cref{def:controllabilityMatrix}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~13.1.
  -/)
  (proof := /-- By \cref{thm:gramian-mulVec-eq-zero-iff}, $W_c(0, T)z = 0$ if and only if
    $z^{\mathsf{T}} e^{At}B = 0$ on $[0, T]$. This holds if and only if
    $z^{\mathsf{T}} A^kB = 0$ for every $k$: in one direction differentiate $k$ times at
    $t = 0$; in the other expand $e^{At} = \sum_k (t^k/k!)A^k$. By Cayley--Hamilton the
    condition for all $k$ is the condition for $k < n$, that is,
    $\mathcal C(A, B)^{\mathsf{T}} z = 0$. -/)]
theorem ker_gramian_eq_ker_transpose_controllabilityMatrix {m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) {T : ℝ} (hT : 0 < T) :
    LinearMap.ker (gramian A B T).mulVecLin =
      LinearMap.ker (controllabilityMatrix A B)ᵀ.mulVecLin :=
  ((reachable_parts A B).1 T hT).1

-- The reachable set is the column space of 𝒞
/-- For `T > 0`, the set of states reachable from the origin at time `T` with admissible inputs
is the column space of the controllability matrix `𝒞(A, B)` (ControlLib's
`reachableSubspace A B`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 13.1. -/
@[blueprint "thm:reachable-eq-range-controllabilityMatrix"
  (title := "The reachable set is the column space of the controllability matrix")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $B \in \mathbb{R}^{n\times m}$. For
    every $T > 0$,
    \[
    \Bigl\{\, e^{AT}\cdot 0 + \int_0^T e^{A(T-\tau)}Bu(\tau)\,d\tau : u \text{ admissible}
    \,\Bigr\} = \mathcal R\bigl(\mathcal C(A, B)\bigr) ,
    \]
    the final states from $x_0 = 0$ (\cref{def:finalState}, \cref{def:admissible}) and the
    column space of the controllability matrix (\cref{def:controllabilityMatrix},
    \cref{def:reachableSubspace}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~13.1.
  -/)
  (proof := /-- From $x_0 = 0$ the final state is $\mathcal L_r u$, so the set is
    $\mathcal R(W_c(0, T))$ by \cref{thm:reachOp-image-eq}, which is
    $\mathcal R(\mathcal C(A, B))$ by \cref{thm:range-gramian-eq-range-ctrb}. -/)]
theorem reachable_eq_range_controllabilityMatrix {m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {T : ℝ} (hT : 0 < T) :
    {x : Fin n → ℝ | ∃ u, Admissible T u ∧ finalState A B T 0 u = x} =
      (LinearMap.range (controllabilityMatrix A B).mulVecLin : Set (Fin n → ℝ)) :=
  ((reachable_parts A B).1 T hT).2

-- Differential equation for the Gramian
/-- As a function of the final time, the Gramian satisfies
`d/dT W_c(0, T) = AW_c(0, T) + W_c(0, T)Aᵀ + BBᵀ` at every real `T`, entry by entry.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 13.3. -/
@[blueprint "thm:hasDerivAt-gramian"
  (title := "Differential equation for the Gramian")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $B \in \mathbb{R}^{n\times m}$. For
    every $T \in \mathbb{R}$ and all $i, j$, the entry $S \mapsto W_c(0, S)_{ij}$
    (\cref{def:gramian}) is differentiable at $T$ with
    \[
    \frac{d}{dT}W_c(0, T)_{ij} = \bigl(AW_c(0, T) + W_c(0, T)A^{\mathsf{T}} +
    BB^{\mathsf{T}}\bigr)_{ij} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~13.3.
  -/)
  (proof := /-- By the fundamental theorem of calculus the derivative of
    $\int_0^T e^{At}BB^{\mathsf{T}} e^{A^{\mathsf{T}} t}\,dt$ is
    $e^{AT}BB^{\mathsf{T}} e^{A^{\mathsf{T}} T}$. Since
    $\frac{d}{dt}\bigl(e^{At}BB^{\mathsf{T}} e^{A^{\mathsf{T}} t}\bigr) =
    A\,e^{At}BB^{\mathsf{T}} e^{A^{\mathsf{T}} t} +
    e^{At}BB^{\mathsf{T}} e^{A^{\mathsf{T}} t}A^{\mathsf{T}}$,
    integrating over $[0, T]$ gives
    $e^{AT}BB^{\mathsf{T}} e^{A^{\mathsf{T}} T} - BB^{\mathsf{T}} = AW_c(0, T) +
    W_c(0, T)A^{\mathsf{T}}$. -/)]
theorem hasDerivAt_gramian {m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (T : ℝ) (i j : Fin n) :
    HasDerivAt (fun S => gramian A B S i j)
      ((A * gramian A B T + gramian A B T * Aᵀ + B * Bᵀ) i j) T :=
  (gramian_hasDerivAt A B).1 T i j

-- The Gramian vanishes at T = 0
/-- The Gramian on the degenerate interval `[0, 0]` is zero: `W_c(0, 0) = 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 13.3. -/
@[blueprint "thm:gramian-zero"
  (title := "The Gramian at T = 0")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $B \in \mathbb{R}^{n\times m}$. Then
    $W_c(0, 0) = 0$ (\cref{def:gramian}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~13.3.
  -/)
  (proof := /-- Every entry is an integral over the interval from $0$ to $0$. -/)]
theorem gramian_zero {m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    gramian A B 0 = 0 :=
  (gramian_hasDerivAt A B).2

-- The states reachable with unit energy form an ellipsoid
/-- If `ẋ = Ax + Bu` is controllable on `[0, T]`, `T > 0`, the set `𝓔_T` of states reachable
from the origin at time `T` with an admissible input of energy at most one is the ellipsoid
`{z : zᵀW_c(0, T)⁻¹z ≤ 1}`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 13.5. -/
@[blueprint "thm:reachable-energy-le-one-eq-ellipsoid"
  (title := "The reachable ellipsoid")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $T > 0$, and let $\dot x = Ax + Bu$ be controllable on $[0, T]$
    (\cref{def:controllableOn}). Let
    \[
    \mathcal E_T = \Bigl\{\, e^{AT}\cdot 0 + \int_0^T e^{A(T-\tau)}Bu(\tau)\,d\tau :
    u \text{ admissible},\ \int_0^T u(t)^{\mathsf{T}} u(t)\,dt \le 1 \,\Bigr\}
    \]
    be the set of states reachable from the origin at time $T$ with an input of energy at most
    one (\cref{def:admissible}, \cref{def:energy}, \cref{def:finalState}). Then
    \[
    \mathcal E_T = \{\, z \in \mathbb{R}^n : z^{\mathsf{T}} W_c(0, T)^{-1}z \le 1 \,\} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~13.5.
  -/)
  (proof := /-- A state $z$ is reached from the origin by some admissible input, and the
    cheapest such input is $u^\star$ with energy $z^{\mathsf{T}} W_c(0, T)^{-1}z$
    (\cref{thm:finalState-steer}, \cref{thm:energy-minEnergyInput},
    \cref{thm:energy-minEnergyInput-le}). So $z$ is reachable with energy at most one if and
    only if $z^{\mathsf{T}} W_c(0, T)^{-1}z \le 1$. -/)]
theorem reachable_energy_le_one_eq_ellipsoid {m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (T : ℝ) (hT : 0 < T) (hc : ControllableOn A B T) :
    {x : Fin n → ℝ | ∃ u ∈ {u : ℝ → Fin m → ℝ | Admissible T u},
        energy T u ≤ 1 ∧ finalState A B T 0 u = x} =
      {z | z ⬝ᵥ ((gramian A B T)⁻¹ *ᵥ z) ≤ 1} :=
  (reachable_ellipsoid A B T hT hc).1

-- The reachable ellipsoid is the image of the unit ball under the square root of the Gramian
/-- If `ẋ = Ax + Bu` is controllable on `[0, T]`, `T > 0`, and `S` is a positive semidefinite
square root of the Gramian (`S * S = W_c(0, T)`), the set `𝓔_T` of states reachable from the
origin with energy at most one is `{Sv : vᵀv ≤ 1}`. Such an `S` exists: Mathlib's `CFC.sqrt`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 13.5. -/
@[blueprint "thm:reachable-energy-le-one-eq-image-sqrt"
  (title := "The reachable ellipsoid as an image of the unit ball")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $T > 0$, and let $\dot x = Ax + Bu$ be controllable on $[0, T]$
    (\cref{def:controllableOn}). Let $\mathcal E_T$ be the set of states reachable from the
    origin at time $T$ with an admissible input of energy at most one, as in
    \cref{thm:reachable-energy-le-one-eq-ellipsoid}. If $S \in \mathbb{R}^{n\times n}$ is
    positive semidefinite with $S^2 = W_c(0, T)$, then
    \[
    \mathcal E_T = \{\, Sv : v \in \mathbb{R}^n,\ v^{\mathsf{T}} v \le 1 \,\} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~13.5.
  -/)
  (proof := /-- $W_c(0, T)$ is positive definite (\cref{thm:controllableOn-iff-gramian-posDef}),
    so $S$ is invertible and symmetric. For $z = Sv$,
    $z^{\mathsf{T}} W_c(0, T)^{-1}z = v^{\mathsf{T}} S(SS)^{-1}Sv = v^{\mathsf{T}} v$, and every
    $z$ is $Sv$ for $v = S^{-1}z$. Conclude with
    \cref{thm:reachable-energy-le-one-eq-ellipsoid}. -/)]
theorem reachable_energy_le_one_eq_image_sqrt {m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (T : ℝ) (hT : 0 < T) (hc : ControllableOn A B T)
    (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosSemidef) (hSS : S * S = gramian A B T) :
    {x : Fin n → ℝ | ∃ u ∈ {u : ℝ → Fin m → ℝ | Admissible T u},
        energy T u ≤ 1 ∧ finalState A B T 0 u = x} =
      {x | ∃ v ∈ {v : Fin n → ℝ | v ⬝ᵥ v ≤ 1}, x = S *ᵥ v} :=
  (reachable_ellipsoid A B T hT hc).2.2.1 S hS hSS

-- The eigenvalues of the Gramian are positive
/-- If `ẋ = Ax + Bu` is controllable on `[0, T]`, `T > 0`, every eigenvalue `λ` of the Gramian
with a unit eigenvector is positive: the semi-axes of the reachable ellipsoid have positive
length `√λ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 13.5. -/
@[blueprint "thm:pos-of-gramian-mulVec-eq-smul"
  (title := "The eigenvalues of the Gramian are positive")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $T > 0$, and let $\dot x = Ax + Bu$ be controllable on $[0, T]$
    (\cref{def:controllableOn}). If $\lambda \in \mathbb{R}$ and $v \in \mathbb{R}^n$ satisfy
    $v^{\mathsf{T}} v = 1$ and $W_c(0, T)v = \lambda v$ (\cref{def:gramian}), then
    $\lambda > 0$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~13.5.
  -/)
  (proof := /-- $\lambda = \lambda v^{\mathsf{T}} v = v^{\mathsf{T}} W_c(0, T)v > 0$, since
    $W_c(0, T)$ is positive definite (\cref{thm:controllableOn-iff-gramian-posDef}) and
    $v \ne 0$. -/)]
theorem pos_of_gramian_mulVec_eq_smul {m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (T : ℝ) (hT : 0 < T) (hc : ControllableOn A B T)
    (lam : ℝ) (v : Fin n → ℝ) (hv : v ⬝ᵥ v = 1) (hW : gramian A B T *ᵥ v = lam • v) :
    0 < lam :=
  ((reachable_ellipsoid A B T hT hc).2.2.2.2 lam v hv hW).1

-- The semi-axes of the reachable ellipsoid
/-- If `ẋ = Ax + Bu` is controllable on `[0, T]`, `T > 0`, and `v` is a unit eigenvector of the
Gramian for the eigenvalue `λ`, the multiple `sv` is reachable from the origin with energy at most
one iff `|s| ≤ √λ`: the reachable ellipsoid has a principal semi-axis of length `√λ` along `v`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 13.5. -/
@[blueprint "thm:smul-mem-reachable-energy-le-one-iff"
  (title := "The semi-axes of the reachable ellipsoid")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $T > 0$, and let $\dot x = Ax + Bu$ be controllable on $[0, T]$
    (\cref{def:controllableOn}). Let $\mathcal E_T$ be the set of states reachable from the
    origin at time $T$ with an admissible input of energy at most one, as in
    \cref{thm:reachable-energy-le-one-eq-ellipsoid}. If $\lambda \in \mathbb{R}$ and
    $v \in \mathbb{R}^n$ satisfy $v^{\mathsf{T}} v = 1$ and $W_c(0, T)v = \lambda v$, then for
    every $s \in \mathbb{R}$
    \[
    sv \in \mathcal E_T \iff \lvert s\rvert \le \sqrt{\lambda} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~13.5.
  -/)
  (proof := /-- $\lambda > 0$ (\cref{thm:pos-of-gramian-mulVec-eq-smul}) and
    $W_c(0, T)^{-1}v = \lambda^{-1}v$, so
    $(sv)^{\mathsf{T}} W_c(0, T)^{-1}(sv) = s^2/\lambda$. By
    \cref{thm:reachable-energy-le-one-eq-ellipsoid}, $sv \in \mathcal E_T$ if and only if
    $s^2 \le \lambda$, that is, $\lvert s\rvert \le \sqrt{\lambda}$. -/)]
theorem smul_mem_reachable_energy_le_one_iff {m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (T : ℝ) (hT : 0 < T) (hc : ControllableOn A B T)
    (lam : ℝ) (v : Fin n → ℝ) (hv : v ⬝ᵥ v = 1) (hW : gramian A B T *ᵥ v = lam • v) (s : ℝ) :
    s • v ∈ {x : Fin n → ℝ | ∃ u ∈ {u : ℝ → Fin m → ℝ | Admissible T u},
        energy T u ≤ 1 ∧ finalState A B T 0 u = x} ↔ |s| ≤ Real.sqrt lam :=
  ((reachable_ellipsoid A B T hT hc).2.2.2.2 lam v hv hW).2 s

-- Companion forms are controllable
/-- The controllable canonical form `(A_c, B_c)`, with `A_c` the companion matrix of
`α₀, …, α_{n-1}` and `B_c = (0, …, 0, β₀)ᵀ`, `β₀ ≠ 0`, is controllable on every `[0, T]`,
`T > 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 13.7. -/
@[blueprint "thm:controllableOn-companion"
  (title := "Companion forms are controllable")
  (latexEnv := "lemma")
  (statement := /-- Let $\alpha_0, \dots, \alpha_{n-1} \in \mathbb{R}$ and $\beta_0 \ne 0$, let
    $A_c$ be the companion matrix of $\alpha$ (\cref{def:matrix-companion}) and
    $B_c = (0, \dots, 0, \beta_0)^{\mathsf{T}}$ (\cref{def:ccfB}). For every $T > 0$, the
    system $\dot x = A_cx + B_cu$ is controllable on $[0, T]$ (\cref{def:controllableOn}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~13.7.
  -/)
  (proof := /-- The square controllability matrix $\mathcal C(A_c, B_c)$ has determinant
    $(-1)^{n(n-1)/2}\beta_0^{\,n} \ne 0$ (\cref{thm:det-controllabilityMatrix-companion}), so
    it has rank $n$, and the Kalman rank condition
    (\cref{thm:controllableOn-iff-rank-ctrb}) applies. -/)]
theorem controllableOn_companion (α : Fin n → ℝ) (β₀ : ℝ) (hβ : β₀ ≠ 0) :
    ∀ T : ℝ, 0 < T → ControllableOn (Matrix.companion α) (ccfB β₀) T :=
  (companion_controllable α β₀ hβ).1

-- The controllability matrix of a companion form
/-- For the controllable canonical form `(A_c, B_c)` with `β₀ ≠ 0`, the controllability matrix,
made square by indexing its columns `(k, 0)` by `k`, has determinant
`(-1)^{n(n-1)/2} β₀ⁿ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 13.7. -/
@[blueprint "thm:det-controllabilityMatrix-companion"
  (title := "The controllability matrix of a companion form")
  (latexEnv := "lemma")
  (statement := /-- Let $\alpha_0, \dots, \alpha_{n-1} \in \mathbb{R}$ and $\beta_0 \ne 0$, let
    $A_c$ be the companion matrix of $\alpha$ (\cref{def:matrix-companion}) and
    $B_c = (0, \dots, 0, \beta_0)^{\mathsf{T}}$ (\cref{def:ccfB}). The single-input
    controllability matrix $\mathcal C(A_c, B_c) = [B_c\ A_cB_c\ \cdots\ A_c^{n-1}B_c] \in
    \mathbb{R}^{n\times n}$ (\cref{def:controllabilityMatrix}) satisfies
    \[
    \det\,\mathcal C(A_c, B_c) = (-1)^{n(n-1)/2}\beta_0^{\,n} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~13.7.
  -/)
  (proof := /-- With $e_n$ the last standard basis vector, $A_c^ke_n$ has a $1$ in row $n - k$
    and zeros above it, for $0 \le k \le n - 1$ (induction on $k$, using
    $A_ce_j = e_{j-1} - \alpha_{j-1}e_n$). Reversing the order of the rows makes
    $\mathcal C(A_c, e_n)$ upper triangular with ones on the diagonal; the reversal has
    $n(n-1)/2$ inversions, so $\det\,\mathcal C(A_c, e_n) = (-1)^{n(n-1)/2}$. Finally
    $B_c = \beta_0e_n$ multiplies each of the $n$ columns by $\beta_0$. -/)]
theorem det_controllabilityMatrix_companion (α : Fin n → ℝ) (β₀ : ℝ) (hβ : β₀ ≠ 0) :
    ((controllabilityMatrix (Matrix.companion α) (ccfB β₀)).submatrix id
        (fun k : Fin n => (k, (0 : Fin 1)))).det =
      (-1) ^ (n * (n - 1) / 2) * β₀ ^ n :=
  (companion_controllable α β₀ hβ).2

-- Modal test: the rank of [λI - J, B̂]
/-- Let `J = M⁻¹AM` be a Jordan form of `A` (over `ℂ`), `B̂ = M⁻¹B`, `λ` an eigenvalue of `A`
with geometric multiplicity `g`, and `B̂_λ` the rows of `B̂` at the last rows of the Jordan blocks
of `J` for `λ`. Then `rank [λI - J, B̂] = (n - g) + rank B̂_λ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 13.9. -/
@[blueprint "thm:rank-fromCols-jordanForm"
  (title := "Modal test: the rank of the PBH matrix in Jordan coordinates")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $B \in \mathbb{R}^{n\times m}$, read
    as complex matrices (\cref{def:matrix-complexify}). Let $M \in \mathbb{C}^{n\times n}$ be
    invertible with $J = M^{-1}AM$ in Jordan form (\cref{def:isJordanForm}), let
    $\hat B = M^{-1}B$, let $\lambda \in \sigma(A)$, and let
    $g = \dim_{\mathbb{C}} \mathcal N(\lambda I - A)$. Let $\hat B_\lambda$ be the matrix
    formed by the rows of $\hat B$ at the last rows of the Jordan blocks of $J$ for $\lambda$
    (\cref{def:jordanLastRows}). Then
    \[
    \operatorname{rank}\begin{bmatrix}\lambda I - J & \hat B\end{bmatrix} = (n - g) +
    \operatorname{rank}\,\hat B_\lambda .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~13.9.
  -/)
  (proof := /-- Order the rows of $[\lambda I - J\ \ \hat B]$ by Jordan block. A row in a block
    for $\mu \ne \lambda$, or a row of a $\lambda$-block other than its last, owns a pivot
    column of $\lambda I - J$ that no other row uses, so in a vanishing combination of the rows
    its coefficient is zero. The last rows of the $\lambda$-blocks vanish in the
    $\lambda I - J$ part and equal the rows of $\hat B_\lambda$ in the $\hat B$ part. So the
    row space has dimension $(n - L) + \operatorname{rank}\,\hat B_\lambda$, with $L$ the
    number of $\lambda$-blocks, and $L = g$ (\cref{thm:card-jordanLastRows-eq-finrank-ker}). -/)]
theorem rank_fromCols_jordanForm {m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (M : Matrix (Fin n) (Fin n) ℂ) (hM : IsUnit M.det)
    (hJ : IsJordanForm (M⁻¹ * complexify A * M)) (μ : ℂ) (hμ : μ ∈ spectrum ℂ (complexify A)) :
    (fromCols (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - M⁻¹ * complexify A * M)
        (M⁻¹ * complexify B)).rank =
      (n - Module.finrank ℂ
        (LinearMap.ker (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A).mulVecLin)) +
      ((M⁻¹ * complexify B).submatrix
        (fun i : jordanLastRows (M⁻¹ * complexify A * M) μ => (i : Fin n)) id).rank :=
  (modal_test A B M hM hJ μ hμ).2.1

end PartsA

section PartsB

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix

variable {n m p : ℕ}
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-! ## The chapter 13 results, one theorem per part

Each theorem below is one part of one of George's results above (the infinite-horizon Gramian,
Theorem 13.4, and discrete-time reachability, Theorem 13.11), stated as he states it and proved
from it. -/

-- The Lyapunov equation determines the infinite-horizon Gramian
/-- If `A` is Hurwitz, every solution `W` of the Lyapunov equation `AW + WAᵀ = −BBᵀ` equals the
infinite-horizon Gramian `W_{c,∞} = gramianInf A B`: the solution is unique among all matrices,
symmetric or not. The chapter 10 port has the uniqueness only among symmetric solutions
(`eq_integral_exp_transpose_mul_mul_exp_of_lyapunov_eq`, applied to `Aᵀ` and `Q = BBᵀ`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 13.4. -/
@[blueprint "thm:eq-gramianInf-of-lyapunov"
  (title := "The Lyapunov equation determines the infinite-horizon Gramian")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ be Hurwitz
    (\cref{def:stability-isHurwitz}), let $B \in \mathbb{R}^{n\times m}$, and let
    $W_{c,\infty}$ be the infinite-horizon Gramian of $(A, B)$ (\cref{def:gramianInf}). If
    $W \in \mathbb{R}^{n\times n}$ satisfies
    \[
    AW + WA^{\mathsf{T}} = -BB^{\mathsf{T}},
    \]
    then $W = W_{c,\infty}$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~13.4.
  -/)
  (proof := /-- $W_{c,\infty}$ itself solves the equation: the derivative of
    $e^{At}BB^{\mathsf{T}}e^{A^{\mathsf{T}} t}$ is
    $Ae^{At}BB^{\mathsf{T}}e^{A^{\mathsf{T}} t} + e^{At}BB^{\mathsf{T}}e^{A^{\mathsf{T}}
    t}A^{\mathsf{T}}$,
    and integrating over $(0, \infty)$, the integrand tending to $0$ because $A$ is Hurwitz, gives
    $AW_{c,\infty} + W_{c,\infty}A^{\mathsf{T}} = -BB^{\mathsf{T}}$. The difference
    $\Delta = W - W_{c,\infty}$ then satisfies $A\Delta + \Delta A^{\mathsf{T}} = 0$, so
    $t \mapsto e^{At}\Delta e^{A^{\mathsf{T}} t}$ has zero derivative. It is constant, equal to
    $\Delta$ at $t = 0$, and tends to $0$ as $t \to \infty$; hence $\Delta = 0$. -/)]
theorem eq_gramianInf_of_lyapunov {m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (hA : IsHurwitz A) (W : Matrix (Fin n) (Fin n) ℝ)
    (hW : A * W + W * Aᵀ = -(B * Bᵀ)) :
    W = gramianInf A B :=
  (gramianInf_spec A B hA).2.2.1 W hW

-- The infinite-horizon Gramian is positive definite iff the system is controllable
/-- If `A` is Hurwitz, the infinite-horizon Gramian `W_{c,∞}` is positive definite if and only if
`(A, B)` is controllable on `[0, T]` (`ControllableOn`) for every `T > 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 13.4. -/
@[blueprint "thm:gramianInf-posDef-iff-controllableOn"
  (title := "The infinite-horizon Gramian is positive definite iff the system is controllable")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ be Hurwitz
    (\cref{def:stability-isHurwitz}), let $B \in \mathbb{R}^{n\times m}$, and let
    $W_{c,\infty}$ be the infinite-horizon Gramian of $(A, B)$ (\cref{def:gramianInf}). Then
    $W_{c,\infty}$ is positive definite if and only if $(A, B)$ is controllable on $[0, T]$
    (\cref{def:controllableOn}) for every $T > 0$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~13.4.
  -/)
  (proof := /-- For $x \in \mathbb{R}^n$,
    $x^{\mathsf{T}} W_{c,\infty} x = \int_0^\infty \lVert x^{\mathsf{T}} e^{At}B\rVert_2^2\,dt$.
    If $W_{c,\infty} > 0$ and $(A, B)$ were not controllable on some $[0, T]$, $T > 0$, there
    would be $x \ne 0$ with $x^{\mathsf{T}} e^{At}B = 0$ for all $t$ (Theorem~13.2), so
    $x^{\mathsf{T}} W_{c,\infty} x = 0$, a contradiction. Conversely, if $(A, B)$ is controllable
    on $[0, 1]$ then $W_c(0, 1) > 0$ (Theorem~13.2), and for $x \ne 0$,
    $x^{\mathsf{T}} W_{c,\infty} x \ge \int_0^1 \lVert x^{\mathsf{T}} e^{At}B\rVert_2^2\,dt
    = x^{\mathsf{T}} W_c(0, 1)x > 0$, the integrand being nonnegative. -/)]
theorem gramianInf_posDef_iff_controllableOn {m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (hA : IsHurwitz A) :
    (gramianInf A B).PosDef ↔ ∀ T, 0 < T → ControllableOn A B T :=
  (gramianInf_spec A B hA).2.2.2

-- The infinite-horizon Gramian is positive definite iff some finite-horizon Gramian is
/-- If `A` is Hurwitz, the infinite-horizon Gramian `W_{c,∞}` is positive definite if and only if
the Gramian `W_c(0, T)` is positive definite for some `T > 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 13.4. -/
@[blueprint "thm:gramianInf-posDef-iff-exists-gramian-posDef"
  (title := "Positive definite iff some finite-horizon Gramian is")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ be Hurwitz
    (\cref{def:stability-isHurwitz}), let $B \in \mathbb{R}^{n\times m}$, and let
    $W_{c,\infty}$ be the infinite-horizon Gramian of $(A, B)$ (\cref{def:gramianInf}). Then
    $W_{c,\infty}$ is positive definite if and only if the Gramian $W_c(0, T)$
    (\cref{def:gramian}) is positive definite for some $T > 0$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~13.4.
  -/)
  (proof := /-- By \cref{thm:gramianInf-posDef-iff-controllableOn}, $W_{c,\infty} > 0$ if and only
    if $(A, B)$ is controllable on $[0, T]$ for every $T > 0$, and controllability on $[0, T]$
    is $W_c(0, T) > 0$ (Theorem~13.2). If $W_{c,\infty} > 0$, take $T = 1$. Conversely, if
    $W_c(0, T) > 0$ for one $T > 0$, then $(A, B)$ is controllable on $[0, T]$, hence on every
    $[0, T']$ with $T' > 0$ (Theorem~13.6), so $W_{c,\infty} > 0$. -/)]
theorem gramianInf_posDef_iff_exists_gramian_posDef {m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (hA : IsHurwitz A) :
    (gramianInf A B).PosDef ↔ ∃ T, 0 < T ∧ (gramian A B T).PosDef :=
  (gramianInf_posDef_iff_gramian A B hA).1

-- The infinite-horizon Gramian is positive definite iff every finite-horizon Gramian is
/-- If `A` is Hurwitz, the infinite-horizon Gramian `W_{c,∞}` is positive definite if and only if
the Gramian `W_c(0, T)` is positive definite for every `T > 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 13.4. -/
@[blueprint "thm:gramianInf-posDef-iff-forall-gramian-posDef"
  (title := "Positive definite iff every finite-horizon Gramian is")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ be Hurwitz
    (\cref{def:stability-isHurwitz}), let $B \in \mathbb{R}^{n\times m}$, and let
    $W_{c,\infty}$ be the infinite-horizon Gramian of $(A, B)$ (\cref{def:gramianInf}). Then
    $W_{c,\infty}$ is positive definite if and only if the Gramian $W_c(0, T)$
    (\cref{def:gramian}) is positive definite for every $T > 0$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~13.4.
  -/)
  (proof := /-- By \cref{thm:gramianInf-posDef-iff-controllableOn}, $W_{c,\infty} > 0$ if and only
    if $(A, B)$ is controllable on $[0, T]$ for every $T > 0$, and for each $T > 0$
    controllability on $[0, T]$ is equivalent to $W_c(0, T) > 0$ (Theorem~13.2). -/)]
theorem gramianInf_posDef_iff_forall_gramian_posDef {m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (hA : IsHurwitz A) :
    (gramianInf A B).PosDef ↔ ∀ T, 0 < T → (gramian A B T).PosDef :=
  (gramianInf_posDef_iff_gramian A B hA).2

-- Controllable in some number of steps iff the Kalman rank condition holds
/-- The discrete-time system `x(t+1) = Ax(t) + Bu(t)` is controllable in some number `N` of steps
(every `x(0)` can be carried to every `x(N)`, with `dtState` the state after `N` steps) if and
only if the controllability matrix `𝒞(A, B)` has rank `n`. ControlLib's
`isControllable_iff_controllabilityMatrix_rank_eq` is the algebraic special case: reachability
from `0` in exactly `n` steps.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 13.11. -/
@[blueprint "thm:dt-controllable-exists-iff-rank-controllabilityMatrix"
  (title := "Discrete time: controllable in some number of steps iff rank C(A, B) = n")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $B \in \mathbb{R}^{n\times m}$. The
    following are equivalent:
    \begin{itemize}
    \item there is $N \in \mathbb{N}$ such that the system $x(t+1) = Ax(t) + Bu(t)$ is
      controllable in $N$ steps: for all $x_0, x_1 \in \mathbb{R}^n$ there is an input sequence
      $u(0), u(1), \dots$ whose solution with $x(0) = x_0$ has $x(N) = x_1$;
    \item $\operatorname{rank}\,\mathcal{C}(A, B) = n$, where $\mathcal{C}(A, B)$ is the
      controllability matrix (\cref{def:controllabilityMatrix}).
    \end{itemize}

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~13.11.
  -/)
  (proof := /-- Controllability in $N$ steps is $\operatorname{rank}\,\mathcal{C}_N = n$
    (\cref{thm:dt-reachable-iff}), i.e.\ $\mathcal{R}(\mathcal{C}_N) = \mathbb{R}^n$. Every column
    block $A^kB$ of $\mathcal{C}_N$ has range inside $\mathcal{R}(\mathcal{C}(A, B))$ (for
    $k \ge n$ by the Cayley--Hamilton theorem), so $\operatorname{rank}\,\mathcal{C}_N = n$ forces
    $\operatorname{rank}\,\mathcal{C}(A, B) = n$. Conversely, if
    $\operatorname{rank}\,\mathcal{C}(A, B) = n$, then $\mathcal{C}_n = \mathcal{C}(A, B)$ and the
    system is controllable in $N = n$ steps. -/)]
theorem dt_controllable_exists_iff_rank_controllabilityMatrix {m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    (∃ N, ∀ x₀ x₁ : Fin n → ℝ, ∃ u, dtState A B x₀ u N = x₁) ↔
      (controllabilityMatrix A B).rank = n :=
  (dt_reachable_iff_rank_ctrb A B).1

-- If rank C(A, B) = n, then n steps suffice
/-- If the controllability matrix `𝒞(A, B)` has rank `n`, the discrete-time system
`x(t+1) = Ax(t) + Bu(t)` is controllable in `n` steps: every `x(0)` can be carried to every
`x(n)` (`dtState` is the state after `n` steps).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 13.11. -/
@[blueprint "thm:dt-controllable-of-rank-controllabilityMatrix"
  (title := "Discrete time: if rank C(A, B) = n, then n steps suffice")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $B \in \mathbb{R}^{n\times m}$, and
    suppose the controllability matrix (\cref{def:controllabilityMatrix}) has
    $\operatorname{rank}\,\mathcal{C}(A, B) = n$. Then the system $x(t+1) = Ax(t) + Bu(t)$ is
    controllable in $n$ steps: for all $x_0, x_1 \in \mathbb{R}^n$ there is an input sequence
    $u(0), u(1), \dots$ whose solution with $x(0) = x_0$ has $x(n) = x_1$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~13.11.
  -/)
  (proof := /-- The $n$-step matrix $\mathcal{C}_n$ (\cref{def:ctrbMatrixN}) is
    $\mathcal{C}(A, B)$, so $\operatorname{rank}\,\mathcal{C}_n = n$, and controllability in $n$
    steps follows from \cref{thm:dt-reachable-iff}. -/)]
theorem dt_controllable_of_rank_controllabilityMatrix {m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (h : (controllabilityMatrix A B).rank = n) :
    ∀ x₀ x₁ : Fin n → ℝ, ∃ u, dtState A B x₀ u n = x₁ :=
  (dt_reachable_iff_rank_ctrb A B).2 h

-- The reachable subspace is constant for N ≥ n
/-- For `N ≥ n`, the range of the `N`-step controllability matrix `𝒞_N` equals the range of
`𝒞_n`: the reachable subspace `ℛ(𝒞_N)` stops growing after `n` steps. ControlLib's
`reachableSubspace_eq_iSup_range` and `reachableSubspace_invariant` are the same Cayley–Hamilton
fact for the reachable subspace of `controllabilityMatrix`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 13.11. -/
@[blueprint "thm:range-ctrbMatrixN-eq-of-le"
  (title := "The reachable subspace is constant for N ≥ n")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $B \in \mathbb{R}^{n\times m}$, and let
    $N \ge n$. Then the $N$-step controllability matrix (\cref{def:ctrbMatrixN}) has the same
    range as the $n$-step one:
    \[
    \mathcal{R}(\mathcal{C}_N) = \mathcal{R}(\mathcal{C}_n).
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~13.11.
  -/)
  (proof := /-- $\mathcal{R}(\mathcal{C}_n) \subseteq \mathcal{R}(\mathcal{C}_N)$ by
    \cref{thm:range-ctrbMatrixN-mono}. Conversely, $\mathcal{R}(\mathcal{C}_N)$ is spanned by the
    ranges of $A^kB$, $k < N$. By the Cayley--Hamilton theorem each $A^k$ is a linear
    combination of $I, A, \dots, A^{n-1}$, so each $A^kBw$ is a linear combination of vectors
    $A^iBw$, $i < n$, which lie in $\mathcal{R}(\mathcal{C}_n)$. -/)]
theorem range_ctrbMatrixN_eq_of_le {m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (N : ℕ) (hN : n ≤ N) :
    LinearMap.range (ctrbMatrixN A B N).mulVecLin =
      LinearMap.range (ctrbMatrixN A B n).mulVecLin :=
  (range_ctrbMatrixN_const A B).1 N hN

end PartsB

section PartsC

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix

variable {n m p : ℕ}
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-! ## The chapter 13 results, one theorem per part

Each theorem below is one part of one of George's results above (the reachability operator and
its adjoint, Definition 13.2, Theorem 13.1 and Propositions 13.1, 13.2; the three notions of
controllability, Proposition 13.4; the main controllability theorem, Theorem 13.10; and the
minimum-energy input of a time-varying system, Theorem 13.5), stated as he states it and proved
from it. The set reachable by admissible inputs, George's `{x | ∃ u, Admissible T u ∧ … = x}`, is
written as the image `f '' {u | Admissible T u}`, which is the same set by definition. -/

-- The reachability operator is linear on admissible inputs
/-- The reachability operator `𝓛_r u = ∫₀ᵀ e^{A(T-τ)}Bu(τ) dτ` (`reachOp`) is linear on the
admissible inputs: `𝓛_r(au + bv) = a𝓛_r(u) + b𝓛_r(v)` for admissible `u`, `v` and real `a`, `b`.
That `au + bv` is again admissible is Mathlib's `MeasureTheory.MemLp.add` and
`MeasureTheory.MemLp.const_smul`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 13.2. -/
@[blueprint "thm:reachOp-smul-add-smul"
  (title := "The reachability operator is linear")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $T > 0$, and let $\mathcal L_r$ be the reachability operator of $(A, B)$ on $[0, T]$
    (\cref{def:reachOp}). For admissible inputs $u, v$ on $[0, T]$ (\cref{def:admissible}) and
    $a, b \in \mathbb{R}$,
    \[
    \mathcal L_r(au + bv) = a\,\mathcal L_r(u) + b\,\mathcal L_r(v) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~13.2.
  -/)
  (proof := /-- An admissible input is square integrable on $(0, T]$, hence integrable there
    ($T$ is finite), and $\tau \mapsto e^{A(T-\tau)}B$ is continuous, hence bounded on
    $[0, T]$. So $\tau \mapsto e^{A(T-\tau)}Bu(\tau)$ and $\tau \mapsto e^{A(T-\tau)}Bv(\tau)$
    are integrable on $[0, T]$, and the claim is linearity of the integral. -/)]
theorem reachOp_smul_add_smul {m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (T : ℝ) (hT : 0 < T) {u v : ℝ → Fin m → ℝ} (a b : ℝ)
    (hu : Admissible T u) (hv : Admissible T v) :
    reachOp A B T (a • u + b • v) = a • reachOp A B T u + b • reachOp A B T v :=
  ((reachOp_spec A B T hT).2.2.1 u v a b hu hv).2

-- The inner product of admissible inputs is defined
/-- For admissible inputs `u`, `v` on `[0, T]` the function `t ↦ u(t)ᵀv(t)` is integrable on
`[0, T]`, so the inner product `⟨u, v⟩ = ∫₀ᵀ u(t)ᵀv(t) dt` of the input space `𝒰_T` is defined.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 13.2. -/
@[blueprint "thm:intervalIntegrable-dotProduct-of-admissible"
  (title := "The inner product of admissible inputs is defined")
  (latexEnv := "lemma")
  (statement := /-- Let $T > 0$ and let $u, v : \mathbb{R} \to \mathbb{R}^m$ be admissible
    inputs on $[0, T]$ (\cref{def:admissible}). Then $t \mapsto u(t)^{\mathsf T} v(t)$ is
    integrable on $[0, T]$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~13.2.
  -/)
  (proof := /-- $u(t)^{\mathsf T} v(t) = \sum_j u_j(t)v_j(t)$, and each $u_j$, $v_j$ is square
    integrable on $(0, T]$. By the Cauchy--Schwarz (H\"older) inequality each product
    $u_jv_j$ is integrable there, and so is the finite sum. -/)]
theorem intervalIntegrable_dotProduct_of_admissible {m : ℕ} (T : ℝ) (hT : 0 < T)
    {u v : ℝ → Fin m → ℝ} (hu : Admissible T u) (hv : Admissible T v) :
    IntervalIntegrable (fun t => u t ⬝ᵥ v t) volume 0 T :=
  (reachOp_spec (0 : Matrix (Fin 0) (Fin 0) ℝ) (0 : Matrix (Fin 0) (Fin m) ℝ) T hT).2.2.2.1
    u v hu hv

-- The inner product of admissible inputs is symmetric
/-- For admissible inputs `u`, `v` on `[0, T]`, `∫₀ᵀ u(t)ᵀv(t) dt = ∫₀ᵀ v(t)ᵀu(t) dt`: the inner
product of the input space `𝒰_T` is symmetric.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 13.2. -/
@[blueprint "thm:intervalIntegral-dotProduct-comm-of-admissible"
  (title := "The inner product of admissible inputs is symmetric")
  (latexEnv := "lemma")
  (statement := /-- Let $T > 0$ and let $u, v : \mathbb{R} \to \mathbb{R}^m$ be admissible
    inputs on $[0, T]$ (\cref{def:admissible}). Then
    \[
    \int_0^T u(t)^{\mathsf T} v(t)\,dt = \int_0^T v(t)^{\mathsf T} u(t)\,dt .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~13.2.
  -/)
  (proof := /-- The integrands agree at every $t$, since
    $u(t)^{\mathsf T} v(t) = v(t)^{\mathsf T} u(t)$. -/)]
theorem intervalIntegral_dotProduct_comm_of_admissible {m : ℕ} (T : ℝ) (hT : 0 < T)
    {u v : ℝ → Fin m → ℝ} (hu : Admissible T u) (hv : Admissible T v) :
    ∫ t in (0)..T, u t ⬝ᵥ v t = ∫ t in (0)..T, v t ⬝ᵥ u t :=
  (reachOp_spec (0 : Matrix (Fin 0) (Fin 0) ℝ) (0 : Matrix (Fin 0) (Fin m) ℝ) T hT).2.2.2.2.1
    u v hu hv

-- The inner product of admissible inputs is linear in its first argument
/-- For admissible inputs `u`, `v`, `w` on `[0, T]` and real `a`, `b`,
`∫₀ᵀ (au(t) + bv(t))ᵀw(t) dt = a∫₀ᵀ u(t)ᵀw(t) dt + b∫₀ᵀ v(t)ᵀw(t) dt`: the inner product of the
input space `𝒰_T` is linear in its first argument.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 13.2. -/
@[blueprint "thm:intervalIntegral-smul-add-smul-dotProduct-of-admissible"
  (title := "The inner product of admissible inputs is linear")
  (latexEnv := "lemma")
  (statement := /-- Let $T > 0$, let $u, v, w : \mathbb{R} \to \mathbb{R}^m$ be admissible
    inputs on $[0, T]$ (\cref{def:admissible}) and let $a, b \in \mathbb{R}$. Then
    \[
    \int_0^T \bigl(a u(t) + b v(t)\bigr)^{\mathsf T} w(t)\,dt
    = a\int_0^T u(t)^{\mathsf T} w(t)\,dt + b\int_0^T v(t)^{\mathsf T} w(t)\,dt .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~13.2.
  -/)
  (proof := /-- Expand $\bigl(a u(t) + b v(t)\bigr)^{\mathsf T} w(t) = a\,u(t)^{\mathsf T} w(t) +
    b\,v(t)^{\mathsf T} w(t)$. Both terms are integrable on $[0, T]$
    (\cref{thm:intervalIntegrable-dotProduct-of-admissible}), so the integral splits and the
    constants come out. -/)]
theorem intervalIntegral_smul_add_smul_dotProduct_of_admissible {m : ℕ} (T : ℝ) (hT : 0 < T)
    {u v w : ℝ → Fin m → ℝ} (a b : ℝ) (hu : Admissible T u) (hv : Admissible T v)
    (hw : Admissible T w) :
    ∫ t in (0)..T, (a • u t + b • v t) ⬝ᵥ w t =
      a * (∫ t in (0)..T, u t ⬝ᵥ w t) + b * ∫ t in (0)..T, v t ⬝ᵥ w t :=
  (reachOp_spec (0 : Matrix (Fin 0) (Fin 0) ℝ) (0 : Matrix (Fin 0) (Fin m) ℝ) T hT).2.2.2.2.2.1
    u v w a b hu hv hw

-- The inner product of admissible inputs is nonnegative
/-- For an admissible input `u` on `[0, T]`, `∫₀ᵀ u(t)ᵀu(t) dt ≥ 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 13.2. -/
@[blueprint "thm:intervalIntegral-dotProduct-self-nonneg-of-admissible"
  (title := "The inner product of admissible inputs is nonnegative")
  (latexEnv := "lemma")
  (statement := /-- Let $T > 0$ and let $u : \mathbb{R} \to \mathbb{R}^m$ be an admissible input
    on $[0, T]$ (\cref{def:admissible}). Then
    \[
    \int_0^T u(t)^{\mathsf T} u(t)\,dt \ge 0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~13.2.
  -/)
  (proof := /-- The integrand $u(t)^{\mathsf T} u(t) = \sum_j u_j(t)^2$ is nonnegative and
    $0 \le T$. -/)]
theorem intervalIntegral_dotProduct_self_nonneg_of_admissible {m : ℕ} (T : ℝ) (hT : 0 < T)
    {u : ℝ → Fin m → ℝ} (hu : Admissible T u) :
    0 ≤ ∫ t in (0)..T, u t ⬝ᵥ u t :=
  ((reachOp_spec (0 : Matrix (Fin 0) (Fin 0) ℝ) (0 : Matrix (Fin 0) (Fin m) ℝ) T hT).2.2.2.2.2.2
    u hu).1

-- The inner product of admissible inputs is definite
/-- For an admissible input `u` on `[0, T]`, `∫₀ᵀ u(t)ᵀu(t) dt = 0` if and only if `u(t) = 0`
for almost every `t ∈ (0, T]`: the inner product of `𝒰_T` is definite once inputs that agree
almost everywhere are identified.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 13.2. -/
@[blueprint "thm:intervalIntegral-dotProduct-self-eq-zero-iff-of-admissible"
  (title := "The inner product of admissible inputs is definite")
  (latexEnv := "lemma")
  (statement := /-- Let $T > 0$ and let $u : \mathbb{R} \to \mathbb{R}^m$ be an admissible input
    on $[0, T]$ (\cref{def:admissible}). Then
    \[
    \int_0^T u(t)^{\mathsf T} u(t)\,dt = 0
    \iff u(t) = 0 \text{ for almost every } t \in (0, T] .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~13.2.
  -/)
  (proof := /-- The integrand $u(t)^{\mathsf T} u(t)$ is nonnegative and integrable on $[0, T]$
    (\cref{thm:intervalIntegrable-dotProduct-of-admissible}), so its integral vanishes if and
    only if it vanishes for almost every $t \in (0, T]$; and $u(t)^{\mathsf T} u(t) = 0$ if and
    only if $u(t) = 0$. -/)]
theorem intervalIntegral_dotProduct_self_eq_zero_iff_of_admissible {m : ℕ} (T : ℝ) (hT : 0 < T)
    {u : ℝ → Fin m → ℝ} (hu : Admissible T u) :
    ∫ t in (0)..T, u t ⬝ᵥ u t = 0 ↔ u =ᵐ[volume.restrict (Set.Ioc 0 T)] 0 :=
  ((reachOp_spec (0 : Matrix (Fin 0) (Fin 0) ℝ) (0 : Matrix (Fin 0) (Fin m) ℝ) T hT).2.2.2.2.2.2
    u hu).2

-- Controllability as surjectivity of the reachability operator
/-- `(A, B)` is controllable on `[0, T]` (`ControllableOn`) if and only if the reachability
operator `𝓛_r` (`reachOp`) maps the admissible inputs onto `ℝⁿ`. ControlLib's `IsControllable` is
the algebraic (rank) notion, not this one.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 13.1. -/
@[blueprint "thm:controllableOn-iff-image-reachOp-eq-univ"
  (title := "Controllability as surjectivity")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $T > 0$, let $\mathcal U_T$ be the set of admissible inputs on $[0, T]$
    (\cref{def:admissible}) and let $\mathcal L_r$ be the reachability operator of $(A, B)$ on
    $[0, T]$ (\cref{def:reachOp}). Then $(A, B)$ is controllable on $[0, T]$
    (\cref{def:controllableOn}) if and only if
    \[
    \mathcal L_r(\mathcal U_T) = \{\mathcal L_r(u) : u \in \mathcal U_T\} = \mathbb{R}^n .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~13.1.
  -/)
  (proof := /-- The final state (\cref{def:finalState}) is
    $x(T) = e^{AT}x(0) + \mathcal L_r(u)$. If $\mathcal L_r(\mathcal U_T) = \mathbb{R}^n$, then
    for any $x(0)$, $x(T)$ some $u \in \mathcal U_T$ has $\mathcal L_r(u) = x(T) - e^{AT}x(0)$,
    and this $u$ steers $x(0)$ to $x(T)$. Conversely, if the system is controllable and
    $z \in \mathbb{R}^n$, steer $x(0) = 0$ to $x(T) = z$ with some $u \in \mathcal U_T$; then
    $\mathcal L_r(u) = z$. -/)]
theorem controllableOn_iff_image_reachOp_eq_univ {m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (T : ℝ) (hT : 0 < T) :
    ControllableOn A B T ↔ reachOp A B T '' {u | Admissible T u} = Set.univ :=
  (controllableOn_iff_reachOp_surjective A B T hT).1

-- The states reachable from the origin
/-- The states reachable at time `T` from `x(0) = 0` by admissible inputs are exactly the range
`𝓛_r(𝒰_T)` of the reachability operator on the admissible inputs.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 13.1. -/
@[blueprint "thm:image-finalState-zero-eq-image-reachOp"
  (title := "The states reachable from the origin")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $T > 0$, let $\mathcal U_T$ be the set of admissible inputs on $[0, T]$
    (\cref{def:admissible}) and let $\mathcal L_r$ be the reachability operator of $(A, B)$ on
    $[0, T]$ (\cref{def:reachOp}). The set of final states $x(T)$ (\cref{def:finalState}) from
    $x(0) = 0$ under inputs $u \in \mathcal U_T$ is
    \[
    \{x(T) : x(0) = 0,\ u \in \mathcal U_T\} = \mathcal L_r(\mathcal U_T) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~13.1.
  -/)
  (proof := /-- With $x(0) = 0$ the final state is $x(T) = e^{AT}0 + \mathcal L_r(u) =
    \mathcal L_r(u)$. -/)]
theorem image_finalState_zero_eq_image_reachOp {m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (T : ℝ) (hT : 0 < T) :
    finalState A B T 0 '' {u | Admissible T u} = reachOp A B T '' {u | Admissible T u} :=
  (controllableOn_iff_reachOp_surjective A B T hT).2.1

-- The states reachable from a given initial state
/-- The states reachable at time `T` from `x(0) = x₀` by admissible inputs form the affine set
`e^{AT}x₀ + 𝓛_r(𝒰_T)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 13.1. -/
@[blueprint "thm:image-finalState-eq-exp-mulVec-add-image-reachOp"
  (title := "The states reachable from a given initial state")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $T > 0$, let $\mathcal U_T$ be the set of admissible inputs on $[0, T]$
    (\cref{def:admissible}) and let $\mathcal L_r$ be the reachability operator of $(A, B)$ on
    $[0, T]$ (\cref{def:reachOp}). For every $x_0 \in \mathbb{R}^n$, the set of final states
    $x(T)$ (\cref{def:finalState}) from $x(0) = x_0$ under inputs $u \in \mathcal U_T$ is
    \[
    \{x(T) : x(0) = x_0,\ u \in \mathcal U_T\}
    = e^{AT}x_0 + \mathcal L_r(\mathcal U_T)
    = \{e^{AT}x_0 + y : y \in \mathcal L_r(\mathcal U_T)\} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~13.1.
  -/)
  (proof := /-- The final state is $x(T) = e^{AT}x_0 + \mathcal L_r(u)$. -/)]
theorem image_finalState_eq_exp_mulVec_add_image_reachOp {m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (T : ℝ) (hT : 0 < T) :
    ∀ x₀ : Fin n → ℝ,
      finalState A B T x₀ '' {u | Admissible T u} =
        (fun y => NormedSpace.exp (T • A) *ᵥ x₀ + y) '' (reachOp A B T '' {u | Admissible T u}) :=
  (controllableOn_iff_reachOp_surjective A B T hT).2.2

-- The adjoint of the reachability operator maps into the admissible inputs
/-- For every `z ∈ ℝⁿ` the signal `𝓛_r^* z = (t ↦ Bᵀe^{Aᵀ(T-t)}z)` (`reachAdj`) is an admissible
input on `[0, T]`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 13.1. -/
@[blueprint "thm:admissible-reachAdj"
  (title := "The adjoint of the reachability operator gives admissible inputs")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $T > 0$, and let $\mathcal L_r^*$ be the adjoint of the reachability operator of $(A, B)$ on
    $[0, T]$ (\cref{def:reachAdj}). For every $z \in \mathbb{R}^n$ the signal
    $\mathcal L_r^* z$ is an admissible input on $[0, T]$ (\cref{def:admissible}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~13.1.
  -/)
  (proof := /-- $t \mapsto B^{\mathsf T}\bigl(e^{A(T-t)}\bigr)^{\mathsf T} z$ is continuous, hence
    bounded on the bounded interval $(0, T]$, hence square integrable there. -/)]
theorem admissible_reachAdj {m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (T : ℝ) (hT : 0 < T) :
    ∀ z : Fin n → ℝ, Admissible T (reachAdj A B T z) :=
  (reachAdj_adjoint A B T hT).1

-- The adjoint identity of the reachability operator
/-- For every admissible input `u` on `[0, T]` and every `z ∈ ℝⁿ`,
`⟨𝓛_r u, z⟩ = ⟨u, 𝓛_r^* z⟩_{𝒰_T}`, that is, `(𝓛_r u)ᵀz = ∫₀ᵀ u(t)ᵀ(𝓛_r^* z)(t) dt`: the map
`reachAdj` is the adjoint of `reachOp`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 13.1. -/
@[blueprint "thm:reachOp-dotProduct-eq-integral-reachAdj"
  (title := "Adjoint of the reachability operator")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $T > 0$, let $\mathcal L_r$ be the reachability operator of $(A, B)$ on $[0, T]$
    (\cref{def:reachOp}) and $\mathcal L_r^*$ its adjoint (\cref{def:reachAdj}). For every
    admissible input $u$ on $[0, T]$ (\cref{def:admissible}) and every $z \in \mathbb{R}^n$,
    \[
    \mathcal L_r(u)^{\mathsf T} z = \int_0^T u(t)^{\mathsf T} (\mathcal L_r^* z)(t)\,dt .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~13.1.
  -/)
  (proof := /-- The integrand $\tau \mapsto e^{A(T-\tau)}Bu(\tau)$ is integrable on $[0, T]$,
    so the constant vector $z$ moves inside the integral:
    \[
    \Bigl(\int_0^T e^{A(T-\tau)}Bu(\tau)\,d\tau\Bigr)^{\mathsf T} z
    = \int_0^T u(\tau)^{\mathsf T} B^{\mathsf T} \bigl(e^{A(T-\tau)}\bigr)^{\mathsf T} z\,d\tau
    = \int_0^T u(\tau)^{\mathsf T} (\mathcal L_r^* z)(\tau)\,d\tau . \qedhere
    \] -/)]
theorem reachOp_dotProduct_eq_integral_reachAdj {m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (T : ℝ) (hT : 0 < T) {u : ℝ → Fin m → ℝ}
    (hu : Admissible T u) (z : Fin n → ℝ) :
    reachOp A B T u ⬝ᵥ z = ∫ t in (0)..T, u t ⬝ᵥ reachAdj A B T z t :=
  (reachAdj_adjoint A B T hT).2.1 u hu z

-- The composite of the reachability operator and its adjoint
/-- `𝓛_r 𝓛_r^*` is multiplication by the matrix `∫₀ᵀ e^{A(T-τ)}BBᵀe^{Aᵀ(T-τ)} dτ` (integrated
entrywise): `𝓛_r(𝓛_r^* z)` is that matrix times `z`, for every `z ∈ ℝⁿ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 13.1. -/
@[blueprint "thm:reachOp-reachAdj-eq-integral-mulVec"
  (title := "The matrix of the reachability operator times its adjoint")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $T > 0$, let $\mathcal L_r$ be the reachability operator of $(A, B)$ on $[0, T]$
    (\cref{def:reachOp}) and $\mathcal L_r^*$ its adjoint (\cref{def:reachAdj}). For every
    $z \in \mathbb{R}^n$,
    \[
    \mathcal L_r(\mathcal L_r^* z) = \Bigl(\int_0^T e^{A(T-\tau)}BB^{\mathsf T}
    \bigl(e^{A(T-\tau)}\bigr)^{\mathsf T}\,d\tau\Bigr) z ,
    \]
    the matrix integral taken entrywise.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~13.1.
  -/)
  (proof := /-- By definition $\mathcal L_r(\mathcal L_r^* z) = \int_0^T e^{A(T-\tau)}BB^{\mathsf T}
    \bigl(e^{A(T-\tau)}\bigr)^{\mathsf T} z\,d\tau$; the integrand is continuous, so the
    constant vector $z$ comes out of the integral, entry by entry. -/)]
theorem reachOp_reachAdj_eq_integral_mulVec {m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (T : ℝ) (hT : 0 < T) (z : Fin n → ℝ) :
    reachOp A B T (reachAdj A B T z) =
      (Matrix.of fun i j => ∫ τ in (0)..T,
        (NormedSpace.exp ((T - τ) • A) * B * Bᵀ * (NormedSpace.exp ((T - τ) • A))ᵀ) i j) *ᵥ z :=
  (reachAdj_adjoint A B T hT).2.2 z

-- The range of the reachability operator is the range of 𝓛_r𝓛_r*
/-- The range `𝓛_r(𝒰_T)` of the reachability operator on the admissible inputs equals the range
of `z ↦ 𝓛_r(𝓛_r^* z)` on `ℝⁿ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 13.2. -/
@[blueprint "thm:image-reachOp-eq-range-reachOp-reachAdj"
  (title := "Range of the reachability operator")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $T > 0$, let $\mathcal U_T$ be the set of admissible inputs on $[0, T]$
    (\cref{def:admissible}), $\mathcal L_r$ the reachability operator of $(A, B)$ on $[0, T]$
    (\cref{def:reachOp}) and $\mathcal L_r^*$ its adjoint (\cref{def:reachAdj}). Then
    \[
    \mathcal L_r(\mathcal U_T) = \{\mathcal L_r(\mathcal L_r^* z) : z \in \mathbb{R}^n\} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~13.2.
  -/)
  (proof := /-- $\mathcal L_r\mathcal L_r^*$ is multiplication by the Gramian $W_c(0, T)$
    (\cref{thm:reachOp-reachAdj-eq-integral-mulVec}, after the substitution
    $t = T - \tau$), which is symmetric. The inclusion $\supseteq$ holds since every
    $\mathcal L_r^* z$ is admissible (\cref{thm:admissible-reachAdj}). For $\subseteq$, the
    range of the symmetric matrix $W_c(0, T)$ is the orthogonal complement of its null space;
    if $W_c(0, T)z = 0$ then
    $0 = z^{\mathsf T} W_c(0, T) z = \int_0^T \lVert (\mathcal L_r^* z)(t)\rVert_2^2\,dt$, so
    the continuous signal $\mathcal L_r^* z$ vanishes, and
    $\mathcal L_r(u)^{\mathsf T} z = \int_0^T u(t)^{\mathsf T}(\mathcal L_r^* z)(t)\,dt = 0$
    for every admissible $u$ (\cref{thm:reachOp-dotProduct-eq-integral-reachAdj}). Hence every
    $\mathcal L_r(u)$ is orthogonal to the null space of $W_c(0, T)$ and lies in its
    range. -/)]
theorem image_reachOp_eq_range_reachOp_reachAdj {m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (T : ℝ) (hT : 0 < T) :
    reachOp A B T '' {u | Admissible T u} =
      Set.range (fun z => reachOp A B T (reachAdj A B T z)) :=
  (range_reachOp A B T hT).1

-- The null space of the adjoint is the orthogonal complement of the range
/-- The vectors `z` with `𝓛_r^* z = 0` almost everywhere on `(0, T]` are exactly the vectors
orthogonal (for the dot product) to the range `𝓛_r(𝒰_T)`: `𝓝(𝓛_r^*) = 𝓡(𝓛_r)^⊥`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 13.2. -/
@[blueprint "thm:ker-reachAdj-eq-orthogonal-image-reachOp"
  (title := "Null space of the adjoint")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $T > 0$, let $\mathcal U_T$ be the set of admissible inputs on $[0, T]$
    (\cref{def:admissible}), $\mathcal L_r$ the reachability operator of $(A, B)$ on $[0, T]$
    (\cref{def:reachOp}) and $\mathcal L_r^*$ its adjoint (\cref{def:reachAdj}). Then
    \[
    \{z \in \mathbb{R}^n : (\mathcal L_r^* z)(t) = 0 \text{ for almost every } t \in (0, T]\}
    = \{z \in \mathbb{R}^n : x^{\mathsf T} z = 0 \text{ for every }
    x \in \mathcal L_r(\mathcal U_T)\} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~13.2.
  -/)
  (proof := /-- If $\mathcal L_r^* z = 0$ almost everywhere on $(0, T]$, then for every
    admissible $u$,
    $\mathcal L_r(u)^{\mathsf T} z = \int_0^T u(t)^{\mathsf T}(\mathcal L_r^* z)(t)\,dt = 0$
    (\cref{thm:reachOp-dotProduct-eq-integral-reachAdj}). Conversely, if $z$ is orthogonal to
    $\mathcal L_r(\mathcal U_T)$, take $u = \mathcal L_r^* z$, which is admissible
    (\cref{thm:admissible-reachAdj}): then
    $0 = \int_0^T (\mathcal L_r^* z)(t)^{\mathsf T}(\mathcal L_r^* z)(t)\,dt$, and the
    nonnegative integrand vanishes almost everywhere on $(0, T]$, hence so does
    $\mathcal L_r^* z$. -/)]
theorem ker_reachAdj_eq_orthogonal_image_reachOp {m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (T : ℝ) (hT : 0 < T) :
    {z : Fin n → ℝ | reachAdj A B T z =ᵐ[volume.restrict (Set.Ioc 0 T)] 0} =
      {z | ∀ x ∈ reachOp A B T '' {u | Admissible T u}, x ⬝ᵥ z = 0} :=
  (range_reachOp A B T hT).2.1

-- Surjectivity of the reachability operator through 𝓛_r𝓛_r*
/-- The reachability operator maps the admissible inputs onto `ℝⁿ` if and only if the map
`z ↦ 𝓛_r(𝓛_r^* z)` of `ℝⁿ` is bijective, that is, the `n × n` matrix `𝓛_r𝓛_r^*` is invertible.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 13.2. -/
@[blueprint "thm:image-reachOp-eq-univ-iff-bijective-reachOp-reachAdj"
  (title := "Surjectivity of the reachability operator")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $T > 0$, let $\mathcal U_T$ be the set of admissible inputs on $[0, T]$
    (\cref{def:admissible}), $\mathcal L_r$ the reachability operator of $(A, B)$ on $[0, T]$
    (\cref{def:reachOp}) and $\mathcal L_r^*$ its adjoint (\cref{def:reachAdj}). Then
    $\mathcal L_r(\mathcal U_T) = \mathbb{R}^n$ if and only if the map
    $\mathbb{R}^n \to \mathbb{R}^n$, $z \mapsto \mathcal L_r(\mathcal L_r^* z)$, is bijective.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~13.2.
  -/)
  (proof := /-- By \cref{thm:image-reachOp-eq-range-reachOp-reachAdj},
    $\mathcal L_r(\mathcal U_T)$ is the range of $z \mapsto \mathcal L_r(\mathcal L_r^* z)$,
    which is a linear map of $\mathbb{R}^n$ (multiplication by a matrix,
    \cref{thm:reachOp-reachAdj-eq-integral-mulVec}). A linear map of a finite-dimensional space
    to itself is surjective if and only if it is bijective. -/)]
theorem image_reachOp_eq_univ_iff_bijective_reachOp_reachAdj {m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (T : ℝ) (hT : 0 < T) :
    reachOp A B T '' {u | Admissible T u} = Set.univ ↔
      Function.Bijective (fun z => reachOp A B T (reachAdj A B T z)) :=
  (range_reachOp A B T hT).2.2

-- Three notions of controllability
/-- On `[0, T]`, `T > 0`, the following are equivalent: (i) `(A, B)` is controllable on `[0, T]`
(`ControllableOn`); (ii) reachability: from `x(0) = 0` every `x(T)` is reached by an admissible
input; (iii) controllability to the origin: every `x(0)` is steered to `x(T) = 0` by an
admissible input. This is George's `controllability_notions_tfae`, with `∃ u, Admissible T u ∧ …`
written `∃ u ∈ {u | Admissible T u}, …`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 13.4. -/
@[blueprint "thm:tfae-controllableOn-reachable-controllableToZero"
  (title := "Three notions of controllability")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $T > 0$, let $\mathcal U_T$ be the set of admissible inputs on $[0, T]$
    (\cref{def:admissible}) and let $x(T)$ denote the final state from $x(0)$ under $u$
    (\cref{def:finalState}). The following are equivalent:
    \begin{enumerate}[label=(\roman*)]
    \item $(A, B)$ is controllable on $[0, T]$ (\cref{def:controllableOn});
    \item for every $x_1 \in \mathbb{R}^n$ some $u \in \mathcal U_T$ steers $x(0) = 0$ to
      $x(T) = x_1$;
    \item for every $x_0 \in \mathbb{R}^n$ some $u \in \mathcal U_T$ steers $x(0) = x_0$ to
      $x(T) = 0$.
    \end{enumerate}

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~13.4.
  -/)
  (proof := /-- (i) $\Rightarrow$ (ii) and (i) $\Rightarrow$ (iii) are special cases. Write
    $x(T) = e^{AT}x(0) + \mathcal L_r(u)$ with the reachability operator
    $\mathcal L_r$ (\cref{def:reachOp}). (ii) says $\mathcal L_r(\mathcal U_T) = \mathbb{R}^n$,
    which is controllability (\cref{thm:controllableOn-iff-image-reachOp-eq-univ}). Under (iii),
    for every $x_0$ the vector $-e^{AT}x_0$ lies in $\mathcal L_r(\mathcal U_T)$; since $e^{AT}$
    is invertible, $-e^{AT}x_0$ ranges over all of $\mathbb{R}^n$, so again
    $\mathcal L_r(\mathcal U_T) = \mathbb{R}^n$. -/)]
theorem tfae_controllableOn_reachable_controllableToZero {m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (T : ℝ) (hT : 0 < T) :
    List.TFAE [ControllableOn A B T,
      ∀ x₁ : Fin n → ℝ, ∃ u ∈ {u : ℝ → Fin m → ℝ | Admissible T u}, finalState A B T 0 u = x₁,
      ∀ x₀ : Fin n → ℝ, ∃ u ∈ {u : ℝ → Fin m → ℝ | Admissible T u}, finalState A B T x₀ u = 0] :=
  controllability_notions_tfae A B T hT

-- Controllability of LTI systems: the equivalent conditions
/-- For any `T > 0` the following are equivalent: (i) `(A, B)` is controllable on `[0, T]`
(`ControllableOn`); (ii) the Gramian `W_c(0, T)` (`gramian`) is invertible; (iii) the
controllability matrix `𝒞(A, B)` (`controllabilityMatrix`) has rank `n`; (iv) every left
eigenvector `η` of `A` (over `ℂ`) has `ηᵀB ≠ 0`; (v) `rank [λI - A, B] = n` for every
`λ ∈ σ(A)`. Condition (vi), on Jordan forms, is `controllability_tfae_jordan`. ControlLib's
algebraic counterparts are `isControllable_iff_controllabilityMatrix_rank_eq` and
`isControllable_iff_hautus` (for complex `A`, `B` and every `μ ∈ ℂ`), about `IsControllable`.
George's (iv) reads "no `η ≠ 0` has `ηᵀA = μηᵀ` and `ηᵀB = 0`"; it is restated here in the
book's positive form.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 13.10. -/
@[blueprint "thm:controllableOn-tfae"
  (title := "Controllability of LTI systems")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $T > 0$, and let $A_{\mathbb C}$, $B_{\mathbb C}$ be their complexifications
    (\cref{def:matrix-complexify}) and $\sigma(A)$ the spectrum of $A_{\mathbb C}$. The following
    are equivalent:
    \begin{enumerate}[label=(\roman*)]
    \item $(A, B)$ is controllable on $[0, T]$ (\cref{def:controllableOn});
    \item the Gramian $W_c(0, T)$ (\cref{def:gramian}) is invertible;
    \item the controllability matrix (\cref{def:controllabilityMatrix}) has
      $\operatorname{rank}\begin{bmatrix}B & AB & \cdots & A^{n-1}B\end{bmatrix} = n$;
    \item for every $\mu \in \mathbb{C}$ and every $\eta \in \mathbb{C}^n$ with $\eta \ne 0$ and
      $\eta^{\mathsf T} A_{\mathbb C} = \mu\,\eta^{\mathsf T}$, one has
      $\eta^{\mathsf T} B_{\mathbb C} \ne 0$;
    \item $\operatorname{rank}_{\mathbb C}\begin{bmatrix}\mu I - A_{\mathbb C} &
      B_{\mathbb C}\end{bmatrix} = n$ for every $\mu \in \sigma(A)$.
    \end{enumerate}

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~13.10, conditions (i)--(v).
  -/)
  (proof := /-- Each condition is compared with (i). (i) $\Leftrightarrow$ (ii) is the Gramian
    test, Theorem~13.2. (i) $\Leftrightarrow$ (iii) is the Kalman rank test, Theorem~13.6:
    both say that no $z \ne 0$ has $z^{\mathsf T} e^{At}B = 0$ for all $t \in [0, T]$, which by
    differentiating at $t = 0$ and by the Cayley--Hamilton theorem is $z^{\mathsf T} A^kB = 0$
    for $k < n$. (i) $\Leftrightarrow$ (iv) is the eigenvector test, Theorem~13.7: a left
    eigenvector with $\eta^{\mathsf T} B = 0$ has $\eta^{\mathsf T} A^kB = \mu^k\eta^{\mathsf T}
    B = 0$ for all $k$, and conversely the left null space of the controllability matrix is
    $A^{\mathsf T}$-invariant and so, when nonzero, contains a left eigenvector (taking real and
    imaginary parts to return to $\mathbb{R}^n$). (i) $\Leftrightarrow$ (v) is the rank test,
    Theorem~13.8: $\eta^{\mathsf T}\begin{bmatrix}\mu I - A & B\end{bmatrix} = 0$ says exactly
    that $\eta$ is a left eigenvector for $\mu$ with $\eta^{\mathsf T} B = 0$, and only
    eigenvalues $\mu$ can drop the rank. -/)]
theorem controllableOn_tfae {m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (T : ℝ) (hT : 0 < T) :
    List.TFAE [ControllableOn A B T,
      IsUnit (gramian A B T).det,
      (controllabilityMatrix A B).rank = n,
      ∀ (μ : ℂ) (η : Fin n → ℂ), η ≠ 0 → η ᵥ* complexify A = μ • η → η ᵥ* complexify B ≠ 0,
      ∀ μ ∈ spectrum ℂ (complexify A),
        (fromCols (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify B)).rank = n] :=
            by
  have e : (¬ ∃ (μ : ℂ) (η : Fin n → ℂ), η ≠ 0 ∧ η ᵥ* complexify A = μ • η ∧
      η ᵥ* complexify B = 0) ↔
      ∀ (μ : ℂ) (η : Fin n → ℂ), η ≠ 0 → η ᵥ* complexify A = μ • η → η ᵥ* complexify B ≠ 0 :=
    ⟨fun h μ η hη hA hB => h ⟨μ, η, hη, hA, hB⟩, fun h ⟨μ, η, hη, hA, hB⟩ => h μ η hη hA hB⟩
  have h := (controllability_tfae A B T hT).1
  rw [e] at h
  exact h

-- Controllability of LTI systems: the Hurwitz clause
/-- If `A` is Hurwitz and `W` solves the Lyapunov equation `AW + WAᵀ = -BBᵀ`, then `(A, B)` is
controllable on `[0, T]`, `T > 0`, if and only if `W` is positive definite. The chapter 10 port
identifies such a `W` (when symmetric) with `∫₀^∞ e^{At}BBᵀe^{Aᵀt} dt`
(`eq_integral_exp_transpose_mul_mul_exp_of_lyapunov_eq`, applied to `Aᵀ` and `Q = BBᵀ`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 13.10. -/
@[blueprint "thm:controllableOn-iff-posDef-of-isHurwitz"
  (title := "Controllability of a Hurwitz system through the Lyapunov equation")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ be Hurwitz
    (\cref{def:stability-isHurwitz}), let $B \in \mathbb{R}^{n\times m}$ and $T > 0$, and let
    $W \in \mathbb{R}^{n\times n}$ satisfy
    \[
    AW + WA^{\mathsf T} = -BB^{\mathsf T} .
    \]
    Then $(A, B)$ is controllable on $[0, T]$ (\cref{def:controllableOn}) if and only if $W$ is
    positive definite.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~13.10, the clause for Hurwitz $A$.
  -/)
  (proof := /-- Since $A$ is Hurwitz, the Lyapunov equation has the unique solution
    $W = W_{c,\infty}$, the infinite-horizon Gramian (\cref{def:gramianInf}), and
    $W_{c,\infty}$ is positive definite if and only if $(A, B)$ is controllable on $[0, T']$ for
    every $T' > 0$ (Theorem~13.4). Controllability on $[0, T']$ does not depend on $T' > 0$
    (it is equivalent to the rank condition of Theorem~13.6), so this is controllability on
    $[0, T]$. -/)]
theorem controllableOn_iff_posDef_of_isHurwitz {m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (T : ℝ) (hT : 0 < T) (hA : IsHurwitz A)
    (W : Matrix (Fin n) (Fin n) ℝ) (hW : A * W + W * Aᵀ = -(B * Bᵀ)) :
    ControllableOn A B T ↔ W.PosDef :=
  (controllability_tfae A B T hT).2 hA W hW

-- Minimum-energy input of a time-varying system: piecewise continuity
/-- If `ẋ = A(t)x + B(t)u` (`A`, `B` piecewise continuous on `[t₀, t₁]`, `t₀ < t₁`) is
controllable on `[t₀, t₁]` (`LTVControllableOn`), then for every `x₀`, `x₁` the input
`u⋆(t) = B(t)ᵀΦ(t₁, t)ᵀW_c(t₀, t₁)⁻¹z`, `z = x₁ - Φ(t₁, t₀)x₀`, is piecewise continuous on
`[t₀, t₁]`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 13.5. -/
@[blueprint "thm:ltv-minEnergy-isPiecewiseContinuousOn"
  (title := "The minimum-energy input is piecewise continuous")
  (latexEnv := "lemma")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ and
    $B : \mathbb{R} \to \mathbb{R}^{n\times m}$ be piecewise continuous on $[t_0, t_1]$
    (\cref{def:isPiecewiseContinuousOn}), $t_0 < t_1$, let $\Phi$ be the state transition matrix
    of $A$ (\cref{def:stm}) and $W = W_c(t_0, t_1)$ the controllability Gramian
    (\cref{def:ltvGramian}), and suppose $\dot x = A(t)x + B(t)u$ is controllable on
    $[t_0, t_1]$ (\cref{def:ltvControllableOn}). For $x_0, x_1 \in \mathbb{R}^n$ let
    $z = x_1 - \Phi(t_1, t_0)x_0$ and
    \[
    u^\star(t) = B(t)^{\mathsf T}\Phi(t_1, t)^{\mathsf T} W^{-1} z \qquad (t \in \mathbb{R}) .
    \]
    Then $u^\star$ is piecewise continuous on $[t_0, t_1]$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~13.5.
  -/)
  (proof := /-- $t \mapsto \Phi(t_1, t)$ is continuous on $[t_0, t_1]$ and $B$ is piecewise
    continuous there, so the pair $\bigl(\Phi(t_1, t), B(t)\bigr)$ is piecewise continuous on
    $[t_0, t_1]$, and $u^\star$ is a continuous function of it. -/)]
theorem ltv_minEnergy_isPiecewiseContinuousOn {m : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (hA : IsPiecewiseContinuousOn (Set.Icc t₀ t₁) A)
    (hB : IsPiecewiseContinuousOn (Set.Icc t₀ t₁) B) (hc : LTVControllableOn A B t₀ t₁)
    (x₀ x₁ : Fin n → ℝ) :
    let W := ltvGramian A B t₀ t₁
    let z := x₁ - stm A t₁ t₀ *ᵥ x₀
    let uStar : ℝ → Fin m → ℝ := fun t => (B t)ᵀ *ᵥ ((stm A t₁ t)ᵀ *ᵥ (W⁻¹ *ᵥ z))
    IsPiecewiseContinuousOn (Set.Icc t₀ t₁) uStar :=
  (ltv_minEnergy A B ht hA hB hc x₀ x₁).1

-- Minimum-energy input of a time-varying system: it steers
/-- If `ẋ = A(t)x + B(t)u` is controllable on `[t₀, t₁]`, the input
`u⋆(t) = B(t)ᵀΦ(t₁, t)ᵀW_c(t₀, t₁)⁻¹z`, `z = x₁ - Φ(t₁, t₀)x₀`, transfers `x(t₀) = x₀` to
`x(t₁) = x₁` (`ltvFinalState`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 13.5. -/
@[blueprint "thm:ltv-minEnergy-ltvFinalState"
  (title := "The minimum-energy input steers")
  (latexEnv := "lemma")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ and
    $B : \mathbb{R} \to \mathbb{R}^{n\times m}$ be piecewise continuous on $[t_0, t_1]$
    (\cref{def:isPiecewiseContinuousOn}), $t_0 < t_1$, let $\Phi$ be the state transition matrix
    of $A$ (\cref{def:stm}) and $W = W_c(t_0, t_1)$ the controllability Gramian
    (\cref{def:ltvGramian}), and suppose $\dot x = A(t)x + B(t)u$ is controllable on
    $[t_0, t_1]$ (\cref{def:ltvControllableOn}). For $x_0, x_1 \in \mathbb{R}^n$ let
    $z = x_1 - \Phi(t_1, t_0)x_0$ and
    $u^\star(t) = B(t)^{\mathsf T}\Phi(t_1, t)^{\mathsf T} W^{-1} z$. Then the final state
    (\cref{def:ltvFinalState}) of $u^\star$ from $x(t_0) = x_0$ is
    \[
    \Phi(t_1, t_0)x_0 + \int_{t_0}^{t_1}\Phi(t_1, \tau)B(\tau)u^\star(\tau)\,d\tau = x_1 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~13.5.
  -/)
  (proof := /-- $W$ is invertible by \cref{thm:ltvControllableOn-iff-ltvGramian}. The integrand
    is $\Phi(t_1, \tau)B(\tau)B(\tau)^{\mathsf T}\Phi(t_1, \tau)^{\mathsf T} W^{-1}z$, piecewise
    continuous on $[t_0, t_1]$, so the constant vector $W^{-1}z$ comes out of the integral and
    the integral is $WW^{-1}z = z$. Hence the final state is $\Phi(t_1, t_0)x_0 + z = x_1$. -/)]
theorem ltv_minEnergy_ltvFinalState {m : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (hA : IsPiecewiseContinuousOn (Set.Icc t₀ t₁) A)
    (hB : IsPiecewiseContinuousOn (Set.Icc t₀ t₁) B) (hc : LTVControllableOn A B t₀ t₁)
    (x₀ x₁ : Fin n → ℝ) :
    let W := ltvGramian A B t₀ t₁
    let z := x₁ - stm A t₁ t₀ *ᵥ x₀
    let uStar : ℝ → Fin m → ℝ := fun t => (B t)ᵀ *ᵥ ((stm A t₁ t)ᵀ *ᵥ (W⁻¹ *ᵥ z))
    ltvFinalState A B t₀ t₁ x₀ uStar = x₁ :=
  (ltv_minEnergy A B ht hA hB hc x₀ x₁).2.1

-- Minimum-energy input of a time-varying system: its energy
/-- If `ẋ = A(t)x + B(t)u` is controllable on `[t₀, t₁]`, the input
`u⋆(t) = B(t)ᵀΦ(t₁, t)ᵀW_c(t₀, t₁)⁻¹z`, `z = x₁ - Φ(t₁, t₀)x₀`, has energy
`∫_{t₀}^{t₁} u⋆(t)ᵀu⋆(t) dt = zᵀW_c(t₀, t₁)⁻¹z`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 13.5. -/
@[blueprint "thm:ltv-minEnergy-energy-eq"
  (title := "Energy of the minimum-energy input")
  (latexEnv := "lemma")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ and
    $B : \mathbb{R} \to \mathbb{R}^{n\times m}$ be piecewise continuous on $[t_0, t_1]$
    (\cref{def:isPiecewiseContinuousOn}), $t_0 < t_1$, let $\Phi$ be the state transition matrix
    of $A$ (\cref{def:stm}) and $W = W_c(t_0, t_1)$ the controllability Gramian
    (\cref{def:ltvGramian}), and suppose $\dot x = A(t)x + B(t)u$ is controllable on
    $[t_0, t_1]$ (\cref{def:ltvControllableOn}). For $x_0, x_1 \in \mathbb{R}^n$ let
    $z = x_1 - \Phi(t_1, t_0)x_0$ and
    $u^\star(t) = B(t)^{\mathsf T}\Phi(t_1, t)^{\mathsf T} W^{-1} z$. Then
    \[
    \int_{t_0}^{t_1} u^\star(t)^{\mathsf T} u^\star(t)\,dt = z^{\mathsf T} W^{-1} z .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~13.5.
  -/)
  (proof := /-- For every input $u$ piecewise continuous on $[t_0, t_1]$ that steers $x_0$ to
    $x_1$,
    \[
    \int_{t_0}^{t_1} u^\star(t)^{\mathsf T} u(t)\,dt
    = (W^{-1}z)^{\mathsf T}\int_{t_0}^{t_1}\Phi(t_1, t)B(t)u(t)\,dt
    = (W^{-1}z)^{\mathsf T} z = z^{\mathsf T} W^{-1} z ,
    \]
    using that $W$ is symmetric. Apply this to $u = u^\star$, which steers
    (\cref{thm:ltv-minEnergy-ltvFinalState}). -/)]
theorem ltv_minEnergy_energy_eq {m : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (hA : IsPiecewiseContinuousOn (Set.Icc t₀ t₁) A)
    (hB : IsPiecewiseContinuousOn (Set.Icc t₀ t₁) B) (hc : LTVControllableOn A B t₀ t₁)
    (x₀ x₁ : Fin n → ℝ) :
    let W := ltvGramian A B t₀ t₁
    let z := x₁ - stm A t₁ t₀ *ᵥ x₀
    let uStar : ℝ → Fin m → ℝ := fun t => (B t)ᵀ *ᵥ ((stm A t₁ t)ᵀ *ᵥ (W⁻¹ *ᵥ z))
    let E : (ℝ → Fin m → ℝ) → ℝ := fun u => ∫ t in t₀..t₁, u t ⬝ᵥ u t
    E uStar = z ⬝ᵥ (W⁻¹ *ᵥ z) :=
  (ltv_minEnergy A B ht hA hB hc x₀ x₁).2.2.1

-- Minimum-energy input of a time-varying system: no steering input uses less energy
/-- If `ẋ = A(t)x + B(t)u` is controllable on `[t₀, t₁]`, every input piecewise continuous on
`[t₀, t₁]` that transfers `x(t₀) = x₀` to `x(t₁) = x₁` uses at least the energy of
`u⋆(t) = B(t)ᵀΦ(t₁, t)ᵀW_c(t₀, t₁)⁻¹z`, `z = x₁ - Φ(t₁, t₀)x₀`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 13.5. -/
@[blueprint "thm:ltv-minEnergy-energy-le"
  (title := "Minimum-energy input of a time-varying system")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ and
    $B : \mathbb{R} \to \mathbb{R}^{n\times m}$ be piecewise continuous on $[t_0, t_1]$
    (\cref{def:isPiecewiseContinuousOn}), $t_0 < t_1$, let $\Phi$ be the state transition matrix
    of $A$ (\cref{def:stm}) and $W = W_c(t_0, t_1)$ the controllability Gramian
    (\cref{def:ltvGramian}), and suppose $\dot x = A(t)x + B(t)u$ is controllable on
    $[t_0, t_1]$ (\cref{def:ltvControllableOn}). For $x_0, x_1 \in \mathbb{R}^n$ let
    $z = x_1 - \Phi(t_1, t_0)x_0$,
    $u^\star(t) = B(t)^{\mathsf T}\Phi(t_1, t)^{\mathsf T} W^{-1} z$ and
    $E(u) = \int_{t_0}^{t_1} u(t)^{\mathsf T} u(t)\,dt$. If $u$ is piecewise continuous on
    $[t_0, t_1]$ and its final state from $x(t_0) = x_0$ (\cref{def:ltvFinalState}) is $x_1$,
    then
    \[
    E(u^\star) \le E(u) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~13.5.
  -/)
  (proof := /-- Both $u$ and $u^\star$ steer $x_0$ to $x_1$, so
    $\int_{t_0}^{t_1} u^\star(t)^{\mathsf T} u(t)\,dt = z^{\mathsf T} W^{-1} z = E(u^\star)$
    (\cref{thm:ltv-minEnergy-energy-eq}). Hence
    \[
    0 \le \int_{t_0}^{t_1}\bigl(u(t) - u^\star(t)\bigr)^{\mathsf T}\bigl(u(t) - u^\star(t)\bigr)
    \,dt = E(u) - 2E(u^\star) + E(u^\star) = E(u) - E(u^\star) . \qedhere
    \] -/)]
theorem ltv_minEnergy_energy_le {m : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (hA : IsPiecewiseContinuousOn (Set.Icc t₀ t₁) A)
    (hB : IsPiecewiseContinuousOn (Set.Icc t₀ t₁) B) (hc : LTVControllableOn A B t₀ t₁)
    (x₀ x₁ : Fin n → ℝ) :
    let W := ltvGramian A B t₀ t₁
    let z := x₁ - stm A t₁ t₀ *ᵥ x₀
    let uStar : ℝ → Fin m → ℝ := fun t => (B t)ᵀ *ᵥ ((stm A t₁ t)ᵀ *ᵥ (W⁻¹ *ᵥ z))
    let E : (ℝ → Fin m → ℝ) → ℝ := fun u => ∫ t in t₀..t₁, u t ⬝ᵥ u t
    ∀ u : ℝ → Fin m → ℝ, IsPiecewiseContinuousOn (Set.Icc t₀ t₁) u →
      ltvFinalState A B t₀ t₁ x₀ u = x₁ → E uStar ≤ E u :=
  (ltv_minEnergy A B ht hA hB hc x₀ x₁).2.2.2

end PartsC

end LinearSystems
