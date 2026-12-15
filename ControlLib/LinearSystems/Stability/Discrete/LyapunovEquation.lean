/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import ControlLib.LinearSystems.Stability.Discrete.Schur
public import ControlLib.MatrixAlgebra.PosDef
public import ControlLib.MatrixAlgebra.QuadraticForm
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.Topology.Instances.Matrix
public import Architect

/-!
# `LinearSystems.Stability.Discrete.LyapunovEquation`

The discrete-time Lyapunov equation `Aᵀ P A - P = -Q` and its relation to the Schur condition:
the discrete-time counterpart of `LinearSystems.Stability.Continuous.LyapunovEquation`.

* `IsSchur.existsUnique_stein` — for Schur `F` and `G` and any `D`, the Stein equation
  `S = F S G + D` has exactly one solution. It is the series `∑ₖ Fᵏ D Gᵏ`
  (`IsSchur.hasSum_stein`) and the limit of `Z(t+1) = F Z(t) G + D` from every `Z(0)`
  (`IsSchur.tendsto_stein_recursion`); with `G = Fᵀ` and `D ⪰ 0` it is positive semidefinite
  (`IsSchur.posSemidef_stein`).
* `IsSchur.exists_posDef_unique_solution_discrete_lyapunov` — for a Schur `A`, every positive
  definite `Q` has a positive definite solution, unique among all matrix solutions.  It is the
  convergent series `P = ∑ₖ (Aᵀ)ᵏ Q Aᵏ`; the geometric envelope of `IsSchur.exists_norm_pow_le`
  makes it converge.  Unlike continuous time no integral is needed.
* `isSchur_of_discreteLyapunovEquation` — conversely, a positive definite solution with positive
  definite forcing certifies that `A` is Schur: paired against an eigenvector `Av = μv` the
  equation reads `(|μ|² - 1) v*Pv = -v*Qv`.
* `DiscreteLyapunovEquation.dotProduct_mulVec_sub` — along `x ↦ A x` the quadratic form
  `xᵀ P x` decreases by exactly `xᵀ Q x`: why a solution is a Lyapunov function.

Norms are the `L∞` operator norm.

Reference: Hespanha, *Linear Systems Theory* (2nd ed.), Chapter 8, Theorem 8.4.
-/

@[expose] public section

namespace LinearSystems

open Filter Matrix Topology
open scoped Matrix.Norms.Operator ComplexOrder

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ## The transpose of a Schur matrix -/

omit [DecidableEq X] in
/-- A matrix and its transpose have the same eigenvalues, so the transpose of a Schur matrix is
Schur. -/
@[blueprint "lem:isSchur-transpose"
  (title := "The transpose of a Schur matrix is Schur")
  (latexEnv := "lemma")
  (statement := /-- If $A$ is Schur (\cref{def:stability-isSchur}) then so is
    $A^{\mathsf T}$. -/)
  (proof := /-- $A$ and $A^{\mathsf T}$ have the same characteristic polynomial, hence the same
    spectrum over $\mathbb{C}$, and the spectrum is the set of eigenvalues
    (\cref{lem:mem-spectrum-iff-exists-eigenpair}). -/)]
lemma IsSchur.transpose {A : Matrix X X ℝ} (hA : IsSchur A) : IsSchur Aᵀ := by
  classical
  intro μ v hv hAv
  have hmem : μ ∈ spectrum ℂ A.complexify := by
    have h : μ ∈ spectrum ℂ (Aᵀ).complexify :=
      (Matrix.mem_spectrum_iff_exists_eigenpair _ _).2 ⟨v, hv, hAv⟩
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly] at h ⊢
    rwa [Matrix.complexify_transpose, Matrix.charpoly_transpose] at h
  obtain ⟨w, hw, hAw⟩ := (Matrix.mem_spectrum_iff_exists_eigenpair _ _).1 hmem
  exact hA μ w hw hAw

/-! ## The Stein equation

`S = F S G + D` with `F` and `G` Schur and any right-hand side `D`. The two forms of the discrete
Lyapunov equation are `S = F S Fᵀ + D` (covariances; `G = Fᵀ`) and `P = Aᵀ P A + Q` (costs;
`F = Aᵀ`, `G = A`). -/

section Stein

variable {Y : Type*} [Fintype Y] [DecidableEq Y] {F : Matrix X X ℝ} {G : Matrix Y Y ℝ}
  {D S : Matrix X Y ℝ}

omit [DecidableEq X] [DecidableEq Y] in
/-- For Schur `F` and `G`, the recursion `Z(t+1) = F Z(t) G + D` converges from every `Z(0)` to
any solution `S` of the Stein equation `S = F S G + D`. -/
@[blueprint "lem:isSchur-tendsto-stein-recursion"
  (title := "The Stein recursion converges")
  (latexEnv := "lemma")
  (statement := /-- Let $F \in \mathbb{R}^{n\times n}$ and $G \in \mathbb{R}^{m\times m}$ be Schur
    (\cref{def:stability-isSchur}), let $D, S \in \mathbb{R}^{n\times m}$ satisfy $S = FSG + D$,
    and let $Z(t+1) = FZ(t)G + D$ for $t = 0, 1, 2, \dots$. Then $Z(t) \to S$ as $t \to \infty$,
    for every $Z(0)$. -/)
  (proof := /-- Subtracting the two equations, $Z(t+1) - S = F(Z(t) - S)G$, so
    $Z(t) - S = F^{t}(Z(0) - S)G^{t}$, which tends to $0$ because $F^{t} \to 0$ and $G^{t} \to 0$
    (\cref{thm:isSchur-iff-tendsto-pow}). -/)]
theorem IsSchur.tendsto_stein_recursion (hF : IsSchur F) (hG : IsSchur G)
    (hS : S = F * S * G + D) {Z : ℕ → Matrix X Y ℝ} (hZ : ∀ t, Z (t + 1) = F * Z t * G + D) :
    Tendsto Z atTop (𝓝 S) := by
  classical
  have herr : ∀ t, Z t - S = F ^ t * (Z 0 - S) * G ^ t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      calc Z (t + 1) - S = F * (Z t - S) * G := by
            rw [hZ, Matrix.mul_sub, Matrix.sub_mul]
            nth_rewrite 1 [hS]
            abel
        _ = F ^ (t + 1) * (Z 0 - S) * G ^ (t + 1) := by
            rw [ih, pow_succ', pow_succ]
            simp only [Matrix.mul_assoc]
  have hcont : Continuous fun p : Matrix X X ℝ × Matrix Y Y ℝ => p.1 * (Z 0 - S) * p.2 := by
    fun_prop
  have hlim : Tendsto (fun t : ℕ => F ^ t * (Z 0 - S) * G ^ t) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (hcont.tendsto (0, 0)).comp
      (((isSchur_iff_tendsto_pow F).1 hF).prodMk_nhds ((isSchur_iff_tendsto_pow G).1 hG))
  simpa [← herr] using hlim.add_const S

omit [DecidableEq X] [DecidableEq Y] in
/-- For Schur `F` and `G` and every right-hand side `D`, the Stein equation `S = F S G + D` has
exactly one solution. -/
@[blueprint "lem:isSchur-existsUnique-stein"
  (title := "The Stein equation has exactly one solution")
  (latexEnv := "lemma")
  (statement := /-- Let $F \in \mathbb{R}^{n\times n}$ and $G \in \mathbb{R}^{m\times m}$ be Schur
    (\cref{def:stability-isSchur}). Then for every $D \in \mathbb{R}^{n\times m}$ there is exactly
    one $S \in \mathbb{R}^{n\times m}$ with $S = FSG + D$. -/)
  (proof := /-- If $S$ and $T$ are solutions, the constant sequence $Z(t) = T$ satisfies the
    recursion of \cref{lem:isSchur-tendsto-stein-recursion}, so it converges to $S$ and $T = S$.
    Hence the linear map $S \mapsto S - FSG$ on $\mathbb{R}^{n\times m}$ is injective. The space
    is finite dimensional, so the map is also surjective. -/)]
theorem IsSchur.existsUnique_stein (hF : IsSchur F) (hG : IsSchur G) (D : Matrix X Y ℝ) :
    ∃! S : Matrix X Y ℝ, S = F * S * G + D := by
  have huniq : ∀ {D S T : Matrix X Y ℝ}, S = F * S * G + D → T = F * T * G + D → T = S :=
    fun hS hT => tendsto_nhds_unique tendsto_const_nhds
      (hF.tendsto_stein_recursion hG hS (Z := fun _ => _) fun _ => hT)
  let L : Matrix X Y ℝ →ₗ[ℝ] Matrix X Y ℝ :=
    { toFun := fun S => S - F * S * G
      map_add' := fun S T => by simp only [Matrix.mul_add, Matrix.add_mul]; abel
      map_smul' := fun c S => by simp [smul_sub] }
  have hinj : Function.Injective L := (injective_iff_map_eq_zero L).2 fun S hS =>
    huniq (D := 0) (by simp) (by rw [add_zero]; exact sub_eq_zero.1 hS)
  obtain ⟨S, hS⟩ := LinearMap.injective_iff_surjective.1 hinj D
  have hS' : S = F * S * G + D := eq_add_of_sub_eq' hS
  exact ⟨S, hS', fun T hT => huniq hS' hT⟩

/-- For Schur `F` and `G`, a solution of the Stein equation `S = F S G + D` is the sum of the
convergent series `∑ₖ Fᵏ D Gᵏ`. -/
@[blueprint "lem:isSchur-hasSum-stein"
  (title := "The Stein solution as a series")
  (latexEnv := "lemma")
  (statement := /-- Let $F \in \mathbb{R}^{n\times n}$ and $G \in \mathbb{R}^{m\times m}$ be Schur
    (\cref{def:stability-isSchur}) and let $D, S \in \mathbb{R}^{n\times m}$ satisfy
    $S = FSG + D$. Then
    \[
    S = \sum_{k=0}^{\infty} F^{k} D\, G^{k} ,
    \]
    the series converging unconditionally. -/)
  (proof := /-- The powers of $F$ and $G$ decay geometrically
    (\cref{thm:isSchur-exists-norm-pow-le}), so the series converges absolutely. Its partial sums
    $Z(t) = \sum_{k<t} F^{k}DG^{k}$ satisfy $Z(t+1) = FZ(t)G + D$, so they tend to $S$
    (\cref{lem:isSchur-tendsto-stein-recursion}). -/)]
theorem IsSchur.hasSum_stein (hF : IsSchur F) (hG : IsSchur G) (hS : S = F * S * G + D) :
    HasSum (fun k : ℕ => F ^ k * D * G ^ k) S := by
  obtain ⟨C, hC, ρ, hρ0, hρ1, hF_bd⟩ := hF.exists_norm_pow_le
  obtain ⟨C', hC', ρ', hρ0', hρ1', hG_bd⟩ := hG.exists_norm_pow_le
  have hs : Summable fun k : ℕ => F ^ k * D * G ^ k := by
    refine Summable.of_norm_bounded (g := fun k => C * ‖D‖ * C' * (ρ * ρ') ^ k)
      ((summable_geometric_of_lt_one (by positivity)
        ((mul_le_of_le_one_right hρ0 hρ1'.le).trans_lt hρ1)).mul_left _) fun k => ?_
    calc ‖F ^ k * D * G ^ k‖ ≤ ‖F ^ k‖ * ‖D‖ * ‖G ^ k‖ :=
          (Matrix.linfty_opNorm_mul _ _).trans
            (mul_le_mul_of_nonneg_right (Matrix.linfty_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ (C * ρ ^ k) * ‖D‖ * (C' * ρ' ^ k) := by gcongr; exacts [hF_bd k, hG_bd k]
      _ = C * ‖D‖ * C' * (ρ * ρ') ^ k := by rw [mul_pow]; ring
  refine hs.hasSum_iff_tendsto_nat.2 (hF.tendsto_stein_recursion hG hS fun t => ?_)
  rw [Finset.sum_range_succ', Matrix.mul_sum, Matrix.sum_mul]
  simp [pow_succ' F, pow_succ G, Matrix.mul_assoc]

end Stein

omit [DecidableEq X] in
/-- For Schur `F` and positive semidefinite `D`, the solution of `S = F S Fᵀ + D` is positive
semidefinite. -/
@[blueprint "lem:isSchur-posSemidef-stein"
  (title := "The Stein solution is positive semidefinite")
  (latexEnv := "lemma")
  (statement := /-- Let $F \in \mathbb{R}^{n\times n}$ be Schur (\cref{def:stability-isSchur}), let
    $D \in \mathbb{R}^{n\times n}$ be symmetric positive semidefinite, and let
    $S \in \mathbb{R}^{n\times n}$ satisfy $S = FSF^{\mathsf T} + D$. Then $S$ is symmetric
    positive semidefinite. -/)
  (proof := /-- $F^{\mathsf T}$ is Schur (\cref{lem:isSchur-transpose}), so
    $S = \sum_{k} F^{k}D(F^{k})^{\mathsf T}$ (\cref{lem:isSchur-hasSum-stein}), a convergent sum
    of positive semidefinite matrices. -/)]
theorem IsSchur.posSemidef_stein {F D S : Matrix X X ℝ} (hF : IsSchur F) (hD : D.PosSemidef)
    (hS : S = F * S * Fᵀ + D) : S.PosSemidef := by
  classical
  refine PosSemidef.of_hasSum (hF.hasSum_stein hF.transpose hS) fun k => ?_
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_pow] using
    hD.mul_mul_conjTranspose_same (F ^ k)

/-! ## Schur gives a solution -/

omit [DecidableEq X] in
/-- **Hespanha, Theorem 8.4, (3) ⟹ (4).**  A Schur matrix admits a positive definite solution of
the discrete-time Lyapunov equation for every positive definite forcing, unique among all matrix
solutions: the series `∑ₖ (Aᵀ)ᵏ Q Aᵏ`.

Reference: Hespanha, *Linear Systems Theory* (2nd ed.), Chapter 8, Theorem 8.4. -/
@[blueprint "thm:isSchur-exists-posDef-unique-discrete-lyapunov"
  (title := "Discrete Lyapunov equation for a Schur matrix")
  (statement := /-- If $A$ is Schur (\cref{def:stability-isSchur}), then for every positive
    definite $Q$ there is a positive definite $P$ with $A^{\mathsf T}PA - P = -Q$
    (\cref{def:discreteLyapunovEquation}), and $P$ is the unique matrix solution.

    Reference: Hespanha, \emph{Linear Systems Theory} (2nd ed.), Chapter 8, Theorem 8.4.
  -/)
  (proof := /-- Take $P = \sum_{k} (A^{\mathsf T})^{k} Q A^{k}$.  It converges because both $A$
    and $A^{\mathsf T}$ are Schur (\cref{lem:isSchur-transpose}), so their powers decay
    geometrically (\cref{thm:isSchur-exists-norm-pow-le}).  Shifting the index,
    $A^{\mathsf T}PA = P - Q$.  The first term is $Q$ and the others are positive semidefinite,
    so $P$ is positive definite (\cref{lem:posSemidef-tsum}).  For uniqueness, a
    difference $W$ of two solutions satisfies $W = A^{\mathsf T}WA$, hence
    $W = (A^{\mathsf T})^{k}WA^{k} \to 0$. -/)]
theorem IsSchur.exists_posDef_unique_solution_discrete_lyapunov {A : Matrix X X ℝ}
    (hA : IsSchur A) (Q : Matrix X X ℝ) (hQ : Q.PosDef) :
    ∃ P : Matrix X X ℝ, P.PosDef ∧ DiscreteLyapunovEquation A P Q ∧
      ∀ S : Matrix X X ℝ, DiscreteLyapunovEquation A S Q → S = P := by
  -- `Aᵀ S A - S = -Q` is the Stein equation `S = Aᵀ S A + Q`.
  have hiff : ∀ S, DiscreteLyapunovEquation A S Q ↔ S = Aᵀ * S * A + Q := fun S => by
    rw [DiscreteLyapunovEquation, ← neg_inj, neg_neg, neg_sub, sub_eq_iff_eq_add']
  obtain ⟨P, hP, huniq⟩ := hA.transpose.existsUnique_stein hA Q
  have hPsd : P.PosSemidef :=
    hA.transpose.posSemidef_stein hQ.posSemidef (by rwa [Matrix.transpose_transpose])
  refine ⟨P, ?_, (hiff P).2 hP, fun S hS => huniq S ((hiff S).1 hS)⟩
  -- `P = Aᵀ P A + Q` with `P ⪰ 0` and `Q ≻ 0`.
  rw [hP]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.PosDef.posSemidef_add (hPsd.conjTranspose_mul_mul_same A) hQ

/-! ## A solution certifies Schur -/

section LyapunovEquation

variable {A P Q : Matrix X X ℝ}

omit [DecidableEq X] in
/-- **Hespanha, Theorem 8.4, (4) ⟹ (3).**  A positive definite solution of the discrete-time
Lyapunov equation with positive definite forcing certifies that `A` is Schur.

Pairing the equation against a complex eigenvector `Av = μv` gives
`(|μ|² - 1) · v*Pv = -v*Qv`, and both quadratic forms are strictly positive, so `|μ| < 1`. -/
@[blueprint "thm:isSchur-of-discreteLyapunovEquation"
  (title := "A discrete Lyapunov certificate proves the spectrum lies in the unit disc")
  (statement := /-- If $P$ and $Q$ are positive definite and $A^{\mathsf T}PA - P = -Q$, then
    $A$ is Schur (\cref{def:stability-isSchur}).

    Reference: Hespanha, \emph{Linear Systems Theory} (2nd ed.), Chapter 8, Theorem 8.4.
  -/)
  (proof := /-- Complexify the equation and pair it against an eigenvector $v$ with eigenvalue
    $\mu$: the left-hand side is $(|\mu|^{2} - 1)\,v^{*}Pv$ and the right-hand side is
    $-v^{*}Qv$.  Both quadratic forms are strictly positive
    (\cref{lem:matrix-posDef-complexify}), so $|\mu|^{2} < 1$. -/)]
theorem isSchur_of_discreteLyapunovEquation (hP : P.PosDef) (hQ : Q.PosDef)
    (h : DiscreteLyapunovEquation A P Q) : IsSchur A := by
  intro μ v hv hAv
  -- The equation, complexified.
  have hc : A.complexifyᵀ * P.complexify * A.complexify - P.complexify = -Q.complexify := by
    simpa [DiscreteLyapunovEquation] using congrArg Matrix.complexify h
  -- Pair it against `v`: the first term contributes `conj μ * μ`.
  have hL : star v ⬝ᵥ ((A.complexifyᵀ * P.complexify * A.complexify) *ᵥ v)
      = (starRingEnd ℂ) μ * μ * (star v ⬝ᵥ (P.complexify *ᵥ v)) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hAv, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, Matrix.complexify_mulVec_star, hAv]
    simp [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, mul_assoc, mul_comm]
  have hpair : ((starRingEnd ℂ) μ * μ - 1) * (star v ⬝ᵥ (P.complexify *ᵥ v))
      = -(star v ⬝ᵥ (Q.complexify *ᵥ v)) := by
    have := congrArg (fun N : Matrix X X ℂ => star v ⬝ᵥ (N *ᵥ v)) hc
    simp only [Matrix.sub_mulVec, dotProduct_sub, Matrix.neg_mulVec, dotProduct_neg] at this
    rw [sub_mul, one_mul, ← hL]
    exact this
  -- Both quadratic forms are strictly positive, so `|μ|² < 1`.
  have hp := (Complex.lt_def.mp (hP.complexify.dotProduct_mulVec_pos hv)).1
  have hq := (Complex.lt_def.mp (hQ.complexify.dotProduct_mulVec_pos hv)).1
  simp only [Complex.zero_re] at hp hq
  have hμ2 : (starRingEnd ℂ) μ * μ = ((‖μ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul']; push_cast; ring
  have hre := congrArg Complex.re hpair
  rw [hμ2, sub_mul, Complex.sub_re, Complex.re_ofReal_mul, one_mul, Complex.neg_re] at hre
  have hsq : ‖μ‖ ^ 2 < 1 := by nlinarith
  nlinarith [norm_nonneg μ]

omit [DecidableEq X] in
/-- **Hespanha, Theorem 8.4, (5) ⟹ (3).**  The discrete Lyapunov *inequality*
`AᵀPA - P ≺ 0` certifies the same thing: take the forcing to be minus the residual. -/
@[blueprint "thm:isSchur-of-posDef-neg-discreteLyapunovResidual"
  (title := "The discrete Lyapunov inequality certifies the Schur condition")
  (statement := /-- If $P$ is positive definite and $-(A^{\mathsf T}PA - P)$ is positive
    definite, then $A$ is Schur (\cref{def:stability-isSchur}).

    Reference: Hespanha, \emph{Linear Systems Theory} (2nd ed.), Chapter 8, Theorem 8.4.
  -/)
  (proof := /-- Take the forcing to be minus the residual and apply
    \cref{thm:isSchur-of-discreteLyapunovEquation}. -/)]
theorem isSchur_of_posDef_neg_discreteLyapunovResidual (hP : P.PosDef)
    (hneg : (-(Aᵀ * P * A - P)).PosDef) : IsSchur A :=
  isSchur_of_discreteLyapunovEquation hP hneg (by simp [DiscreteLyapunovEquation])

/-! ## The equivalences -/

omit [DecidableEq X] in
/-- **Hespanha, Theorem 8.4, (3) ⟺ (4).**  `A` is Schur exactly when every positive definite
forcing admits a positive definite solution of the discrete Lyapunov equation, unique among all
matrix solutions. -/
@[blueprint "thm:isSchur-iff-forall-posDef-exists-discrete-solution"
  (title := "Schur is solvability of the discrete Lyapunov equation for every forcing")
  (statement := /-- A real square matrix $A$ is Schur (\cref{def:stability-isSchur}) if and only
    if for every positive definite $Q$ there is a positive definite $P$ with
    $A^{\mathsf T}PA - P = -Q$ (\cref{def:discreteLyapunovEquation}), unique among all matrix
    solutions.

    Reference: Hespanha, \emph{Linear Systems Theory} (2nd ed.), Chapter 8, Theorem 8.4.
  -/)
  (proof := /-- Forwards is \cref{thm:isSchur-exists-posDef-unique-discrete-lyapunov}.
    Backwards, instantiate the forcing at $Q = I$ and apply
    \cref{thm:isSchur-of-discreteLyapunovEquation}. -/)]
theorem isSchur_iff_forall_posDef_exists_discrete_solution (A : Matrix X X ℝ) :
    IsSchur A ↔ ∀ R : Matrix X X ℝ, R.PosDef →
      ∃ S : Matrix X X ℝ, S.PosDef ∧ DiscreteLyapunovEquation A S R ∧
        ∀ T : Matrix X X ℝ, DiscreteLyapunovEquation A T R → T = S := by
  classical
  refine ⟨fun hA R hR => hA.exists_posDef_unique_solution_discrete_lyapunov R hR, fun h => ?_⟩
  obtain ⟨S, hS, hEq, -⟩ := h 1 Matrix.PosDef.one
  exact isSchur_of_discreteLyapunovEquation hS Matrix.PosDef.one hEq

omit [DecidableEq X] in
/-- **Hespanha, Theorem 8.4, (3) ⟺ (5).**  `A` is Schur exactly when some positive definite `P`
makes the discrete Lyapunov residual negative definite. -/
@[blueprint "thm:isSchur-iff-exists-posDef-discreteLyapunovResidual"
  (title := "Schur is the existence of one discrete Lyapunov certificate")
  (statement := /-- A real square matrix $A$ is Schur (\cref{def:stability-isSchur}) if and only
    if some positive definite $P$ makes $-(A^{\mathsf T}PA - P)$ positive definite.

    Reference: Hespanha, \emph{Linear Systems Theory} (2nd ed.), Chapter 8, Theorem 8.4.
  -/)
  (proof := /-- Forwards, solve the equation with $Q = I$
    (\cref{thm:isSchur-exists-posDef-unique-discrete-lyapunov}); the residual is then $-I$.
    Backwards is \cref{thm:isSchur-of-posDef-neg-discreteLyapunovResidual}. -/)]
theorem isSchur_iff_exists_posDef_discreteLyapunovResidual (A : Matrix X X ℝ) :
    IsSchur A ↔ ∃ S : Matrix X X ℝ, S.PosDef ∧ (-(Aᵀ * S * A - S)).PosDef := by
  classical
  refine ⟨fun hA => ?_, fun ⟨S, hS, hneg⟩ => isSchur_of_posDef_neg_discreteLyapunovResidual hS
    hneg⟩
  obtain ⟨S, hS, hEq, -⟩ := hA.exists_posDef_unique_solution_discrete_lyapunov 1 Matrix.PosDef.one
  refine ⟨S, hS, ?_⟩
  rw [show Aᵀ * S * A - S = -1 from hEq]
  simpa using Matrix.PosDef.one

/-! ## Along the system -/

omit [DecidableEq X] in
/-- Along `x ↦ A x`, the quadratic form of a solution of the discrete Lyapunov equation
decreases by exactly `xᵀ Q x`: what makes a solution a Lyapunov function. -/
@[blueprint "lem:discreteLyapunovEquation-dotProduct-mulVec-sub"
  (title := "Decrease of the quadratic form along a discrete LTI system")
  (latexEnv := "lemma")
  (statement := /-- If $A^{\mathsf T}PA - P = -Q$ (\cref{def:discreteLyapunovEquation}), then
    for every $x$,
    \[
      (Ax)^{\mathsf T} P (Ax) - x^{\mathsf T} P x = -x^{\mathsf T} Q x.
    \] -/)
  (proof := /-- $(Ax)^{\mathsf T}P(Ax) = x^{\mathsf T}(A^{\mathsf T}PA)x$, and
    $A^{\mathsf T}PA = P - Q$. -/)]
theorem DiscreteLyapunovEquation.dotProduct_mulVec_sub (h : DiscreteLyapunovEquation A P Q)
    (x : X → ℝ) :
    (A *ᵥ x) ⬝ᵥ (P *ᵥ (A *ᵥ x)) - x ⬝ᵥ (P *ᵥ x) = -(x ⬝ᵥ (Q *ᵥ x)) := by
  have hAPA : Aᵀ * (P * A) = P - Q := by
    rw [← Matrix.mul_assoc]
    calc Aᵀ * P * A = (Aᵀ * P * A - P) + P := by abel
      _ = P - Q := by rw [show Aᵀ * P * A - P = -Q from h]; abel
  have h_move : (A *ᵥ x) ⬝ᵥ (P *ᵥ (A *ᵥ x)) = x ⬝ᵥ ((Aᵀ * (P * A)) *ᵥ x) := by
    conv_rhs => rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose]
  rw [h_move, hAPA, Matrix.sub_mulVec, dotProduct_sub]
  ring

end LyapunovEquation

end LinearSystems
