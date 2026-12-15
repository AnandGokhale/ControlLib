# Review: new public statements from removing repeated proofs

The book port proved many facts several times. Each fact below is now stated once, in its most general
useful form, and the copies use it. Everything here is already proved; please check that the
**statements** are what you want. Tick a box to approve, or write a comment under it.

Sections 1 to 3 are the new general results and deserve the closest look. Section 4 is existing content
that became public or got a missing public part.

## 1. Lyapunov and Stein equations

The Stein equation is the discrete Lyapunov equation. With two Schur matrices `F` and `G`, one lemma
covers both the covariance form `S = F S Fᵀ + D` and the cost form `P = Aᵀ P A + Q`.

### 1. The recursion Z(t+1) = F Z(t) G + D converges to the Stein solution

- [ ] `lem:isSchur-tendsto-stein-recursion` · [LyapunovEquation.lean:98](../../LinearSystems/Stability/Discrete/LyapunovEquation.lean#L98)

```lean
theorem IsSchur.tendsto_stein_recursion (hF : IsSchur F) (hG : IsSchur G)
    (hS : S = F * S * G + D) {Z : ℕ → Matrix X Y ℝ} (hZ : ∀ t, Z (t + 1) = F * Z t * G + D) :
    Tendsto Z atTop (𝓝 S)
```

Replaces the limit arguments for covariance recursions in the stochastic LQ, Kalman filter and LQG chapters.

### 2. The Stein equation has exactly one solution, for any right-hand side

- [ ] `lem:isSchur-existsUnique-stein` · [LyapunovEquation.lean:134](../../LinearSystems/Stability/Discrete/LyapunovEquation.lean#L134)

```lean
theorem IsSchur.existsUnique_stein (hF : IsSchur F) (hG : IsSchur G) (D : Matrix X Y ℝ) :
    ∃! S : Matrix X Y ℝ, S = F * S * G + D
```

Previously available only for a positive definite right-hand side; re-proved in four chapters.

### 3. The Stein solution is the series Σ Fᵏ D Gᵏ

- [ ] `lem:isSchur-hasSum-stein` · [LyapunovEquation.lean:165](../../LinearSystems/Stability/Discrete/LyapunovEquation.lean#L165)

```lean
theorem IsSchur.hasSum_stein (hF : IsSchur F) (hG : IsSchur G) (hS : S = F * S * G + D) :
    HasSum (fun k : ℕ => F ^ k * D * G ^ k) S
```

For the book results that name the series.

### 4. A positive semidefinite right-hand side gives a positive semidefinite solution

- [ ] `lem:isSchur-posSemidef-stein` · [LyapunovEquation.lean:197](../../LinearSystems/Stability/Discrete/LyapunovEquation.lean#L197)

```lean
theorem IsSchur.posSemidef_stein {F D S : Matrix X X ℝ} (hF : IsSchur F) (hD : D.PosSemidef)
    (hS : S = F * S * Fᵀ + D) : S.PosSemidef
```

The existing positive definite theorem is now proved from this and uniqueness (59 proof lines became 12; its statement did not change).

### 5. Continuous time: exactly one Lyapunov solution for any right-hand side

- [ ] `lem:isHurwitz-existsUnique-continuousLyapunovEquation` · [LyapunovEquation.lean:489](../../LinearSystems/Stability/Continuous/LyapunovEquation.lean#L489)

```lean
theorem IsHurwitz.existsUnique_continuousLyapunovEquation {A : Matrix X X ℝ} (hA : IsHurwitz A)
    (Q : Matrix X X ℝ) : ∃! P : Matrix X X ℝ, ContinuousLyapunovEquation A P Q
```

Uniqueness was proved four times.

### 6. Continuous time: semidefinite right-hand side gives a semidefinite solution

- [ ] `lem:isHurwitz-posSemidef-of-continuousLyapunovEquation` · [LyapunovEquation.lean:514](../../LinearSystems/Stability/Continuous/LyapunovEquation.lean#L514)

```lean
theorem IsHurwitz.posSemidef_of_continuousLyapunovEquation {A P Q : Matrix X X ℝ}
    (hA : IsHurwitz A) (hQ : Q.PosSemidef) (h : ContinuousLyapunovEquation A P Q) :
    P.PosSemidef
```

Used for LQR costs.

### 7. Semidefinite Lyapunov lemma for a detectable pair

- [ ] `lem:isHurwitz-of-lyapunov-of-isDetectable` · [Stabilizability.lean:5792](../../LinearSystems/KalmanDecomposition/Stabilizability.lean#L5792)

```lean
theorem isHurwitz_of_lyapunov_of_isDetectable {A F P Q : Matrix (Fin n) (Fin n) ℝ}
    {C : Matrix (Fin p) (Fin n) ℝ} (hAC : IsDetectable A C) (hP : P.PosSemidef)
    (hQ : Q.PosSemidef) (h : ContinuousLyapunovEquation F P Q)
    (hker : ∀ x, Q *ᵥ x = 0 → C *ᵥ x = 0 ∧ F *ᵥ x = A *ᵥ x) : IsHurwitz F
```

`F` is the closed loop, e.g. `A + BK` or `A - LC`, and `(A, C)` is the open-loop detectable pair. The last
hypothesis says: where `Q` vanishes, the output is zero and the feedback does nothing. Replaces five
separate proofs (observer Gramian gain, two LQR lemmas, the CARE, the feedback Gramian).

### 8. The same in discrete time

- [ ] `lem:isSchur-of-lyapunov-of-isDetectableDT` · [Stabilizability.lean:5831](../../LinearSystems/KalmanDecomposition/Stabilizability.lean#L5831)

```lean
theorem isSchur_of_lyapunov_of_isDetectableDT {A F P Q : Matrix (Fin n) (Fin n) ℝ}
    {C : Matrix (Fin p) (Fin n) ℝ} (hAC : IsDetectableDT A C) (hP : P.PosSemidef)
    (hQ : Q.PosSemidef) (h : DiscreteLyapunovEquation F P Q)
    (hker : ∀ x, Q *ᵥ x = 0 → C *ᵥ x = 0 ∧ F *ᵥ x = A *ᵥ x) : IsSchur F
```

Used for the discrete algebraic Riccati equation.

## 2. Jordan and Schur forms

George's separate proof of the Jordan form is gone; his results now come from `Matrix.jordan_form`.

### 9. Characteristic polynomial of a Jordan matrix

- [ ] `lem:charpoly-jordanMatrix` · [Jordan.lean:307](../../MatrixAlgebra/Jordan.lean#L307)

```lean
theorem charpoly_jordanMatrix [CommRing R] {n : Type*} [Fintype n] [DecidableEq n] {q : ℕ}
    (μ : Fin q → R) (k : Fin q → ℕ) (e : (Σ b, Fin (k b)) ≃ n) :
    (jordanMatrix μ k e).charpoly = ∏ b, (X - C (μ b)) ^ k b
```

Replaces the multiplicity counts inside the second Jordan proof.

### 10. A Jordan chain gives A X = X J

- [ ] `lem:mul-eq-mul-jordanBlock-of-chain` · [Jordan.lean:344](../../MatrixAlgebra/Jordan.lean#L344)

```lean
theorem mul_eq_mul_jordanBlock_of_chain [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n R) (μ : R) {k : ℕ} (x : Fin k → n → R)
    (h0 : ∀ i : Fin k, (i : ℕ) = 0 → (A - μ • (1 : Matrix n n R)) *ᵥ x i = 0)
    (hs : ∀ i j : Fin k, (j : ℕ) = (i : ℕ) + 1 → (A - μ • (1 : Matrix n n R)) *ᵥ x j = x i) :
    A * Matrix.of (fun r j => x j r) = Matrix.of (fun r j => x j r) * jordanBlock k μ
```

Matrix form of the chain relations.

### 11. The characteristic polynomial splits with a list of roots indexed like the matrix

- [ ] `lem:exists-charpoly-eq-prod-X-sub-C` · [Triangularization.lean:196](../../MatrixAlgebra/Triangularization.lean#L196)

```lean
theorem exists_charpoly_eq_prod_X_sub_C {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    [IsAlgClosed K] (A : Matrix n n K) :
    ∃ lam : n → K, A.charpoly = ∏ i, (X - C (lam i))
```

Over any algebraically closed field.

### 12. Schur form with prescribed order of the diagonal, over ℝ or ℂ

- [ ] `thm:schur-triangularization-of-charpoly-eq-prod` · [Triangularization.lean:233](../../MatrixAlgebra/Triangularization.lean#L233)

```lean
theorem schur_triangularization_of_charpoly_eq_prod {𝕜 : Type*} [RCLike 𝕜] (A : Matrix n n 𝕜)
    (lam : n → 𝕜) (h : A.charpoly = ∏ i, (X - C (lam i))) :
    ∃ U ∈ Matrix.unitaryGroup n 𝕜, (star U * A * U).IsUpperTriangular ∧
      ∀ i, (star U * A * U) i i = lam i
```

Covers George's real and complex statements and ControlLib's own; three proofs became one.

## 3. Riccati, estimation, observers



### 13. The quadratic term of one Riccati step

- [ ] `lem:transpose-lqrGain-mul-mul-lqrGain` · [FiniteHorizonLQR.lean:295](../../LinearSystems/FiniteHorizonLQR.lean#L295)

```lean
theorem transpose_lqrGain_mul_mul_lqrGain (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hR : Rᵀ = R) (hP : Pᵀ = P) :
    (lqrGain A B R P)ᵀ * (R + Bᵀ * P * B) * lqrGain A B R P =
      Q + Aᵀ * P * A - riccatiStep A B Q R P
```

Proved twice along the recursion in the LQG chapter.

### 14. Conditioning a function of two independent variables on one of them

- [ ] `lem:condDistrib-comp-prodMk-of-indepFun` · [LinearEstimation.lean:1117](../../LinearSystems/LinearEstimation.lean#L1117)

```lean
theorem condDistrib_comp_prodMk_of_indepFun {Ω β γ E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    {μ : Measure Ω} [IsFiniteMeasure μ] {e : Ω → β} {r : Ω → γ} (he : AEMeasurable e μ)
    (hr : AEMeasurable r μ) (hind : IndepFun e r μ) {F : β × γ → E} (hF : Measurable F) :
    condDistrib (fun ω => F (e ω, r ω)) e μ =ᵐ[μ.map e]
      fun c => (μ.map r).map fun u => F (c, u)
```

One kernel argument that was written out three times. No Mathlib version was found.

### 15. The weighted observability Gramian is the unweighted one for A + γI

- [ ] `lem:weightedObsSlidingGramian-eq` · [Observers.lean:1333](../../LinearSystems/Observers.lean#L1333)

```lean
theorem weightedObsSlidingGramian_eq {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (T γ t : ℝ) :
    weightedObsSlidingGramian A C T γ t =
      obsSlidingGramian (fun s => A s + γ • (1 : Matrix (Fin n) (Fin n) ℝ)) C T t
```

Observability version of the existing `weightedSlidingGramian_eq`.

## 4. Existing facts that became public

These were private, or parts of a private bundle, in their own chapter, so later chapters had copied them.
A few hypotheses were weakened on the way (for example `CommRing` to `Semiring`).

### 16. Complexification commutes with applying a matrix to a real vector

- [ ] `lem:complexify-mulVec-ofReal` · [Complexify.lean:130](../../MatrixAlgebra/Complexify.lean#L130)

```lean
lemma complexify_mulVec_ofReal (M : Matrix m X ℝ) (v : X → ℝ) :
    M.complexify *ᵥ (fun i => (v i : ℂ)) = fun i => ((M *ᵥ v) i : ℂ)
```



### 17. Jordan block = μI + nilpotent part

- [ ] `lem:jordanBlock-eq-smul-one-add` · [Jordan.lean:135](../../MatrixAlgebra/Jordan.lean#L135)

```lean
theorem jordanBlock_eq_smul_one_add [Semiring R] (k : ℕ) (μ : R) :
    jordanBlock k μ = μ • (1 : Matrix (Fin k) (Fin k) R) + jordanBlock k 0
```



### 18. The nilpotent part is nilpotent

- [ ] `lem:jordanBlock-zero-pow-eq-zero` · [Jordan.lean:150](../../MatrixAlgebra/Jordan.lean#L150)

```lean
theorem jordanBlock_zero_pow_eq_zero [Semiring R] (k j : ℕ) (hj : k ≤ j) :
    (jordanBlock k (0 : R)) ^ j = 0
```



### 19. Entries of a polynomial in the nilpotent part

- [ ] `lem:sum-smul-jordanBlock-zero-pow-apply` · [Jordan.lean:170](../../MatrixAlgebra/Jordan.lean#L170)

```lean
theorem sum_smul_jordanBlock_zero_pow_apply [Semiring R] (k : ℕ) (a : ℕ → R) (i j : Fin k) :
    (∑ l ∈ Finset.range k, a l • (jordanBlock k (0 : R)) ^ l) i j =
      if i ≤ j then a ((j : ℕ) - i) else 0
```



### 20. Powers of a Jordan block

- [ ] `lem:jordanBlock-pow-eq-sum` · [Jordan.lean:206](../../MatrixAlgebra/Jordan.lean#L206)

```lean
theorem jordanBlock_pow_eq_sum [CommSemiring R] (k : ℕ) (μ : R) (j : ℕ) :
    (jordanBlock k μ) ^ j = ∑ l ∈ Finset.range k,
      ((j.choose l : R) * μ ^ (j - l)) • (jordanBlock k (0 : R)) ^ l
```



### 21. A Jordan chain is linearly independent

- [ ] `lem:linearIndependent-of-chain` · [Jordan.lean:474](../../MatrixAlgebra/Jordan.lean#L474)

```lean
theorem _root_.Module.End.linearIndependent_of_chain {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (N : V →ₗ[K] V) : ∀ {k : ℕ} (x : Fin k → V),
    (∀ i : Fin k, (i : ℕ) = 0 → x i ≠ 0 ∧ N (x i) = 0) →
    (∀ i j : Fin k, (j : ℕ) = (i : ℕ) + 1 → N (x j) = x i) → LinearIndependent K x
```



### 22. To prove an additive property for all vectors, prove it for generalized eigenvectors

- [ ] `lem:forall-of-genEigenvector` · [Jordan.lean:2014](../../MatrixAlgebra/Jordan.lean#L2014)

```lean
lemma forall_of_genEigenvector {K : Type*} [Field K] [IsAlgClosed K] (M : Matrix n n K)
    (p : (n → K) → Prop) (h0 : p 0) (hadd : ∀ x y, p x → p y → p (x + y))
    (hgen : ∀ μ ∈ spectrum K M, ∀ w : n → K, (M - μ • 1) ^ Fintype.card n *ᵥ w = 0 → p w)
    (v : n → K) : p v
```



### 23. The exponential on a generalized eigenvector is a finite sum

- [ ] `lem:exp-smul-mulVec-of-pow-mulVec-eq-zero` · [Jordan.lean:2048](../../MatrixAlgebra/Jordan.lean#L2048)

```lean
lemma exp_smul_mulVec_of_pow_mulVec_eq_zero {𝕜 : Type*} [RCLike 𝕜] (M : Matrix n n 𝕜) (μ : 𝕜)
    (k : ℕ) (v : n → 𝕜) (hv : (M - μ • 1) ^ k *ᵥ v = 0) (t : 𝕜) :
    NormedSpace.exp (t • M) *ᵥ v = NormedSpace.exp (t * μ) •
      ∑ i ∈ Finset.range k, ((i.factorial : 𝕜)⁻¹ * t ^ i) • ((M - μ • 1) ^ i *ᵥ v)
```



### 24. Solution formula for x(k+1) = A x(k) + B u(k)

- [ ] `lem:dtState-eq-pow-mulVec-add-sum` · [MatrixFunctions.lean:1886](../../LinearSystems/MatrixFunctions.lean#L1886)

```lean
lemma dtState_eq_pow_mulVec_add_sum {ι : Type*} [Fintype ι] (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) ι ℝ) (x₀ : Fin n → ℝ) (u : ℕ → ι → ℝ) (N : ℕ) :
    dtState A B x₀ u N = (A ^ N) *ᵥ x₀ + ∑ k : Fin N, (A ^ (N - 1 - k) * B) *ᵥ u k
```



### 25. If ‖exp(tA)‖ → 0 then the linear system is asymptotically stable

- [ ] `lem:isAsymptoticallyStable-linear-of-tendsto-opNorm-two-expm` · [LTIStability.lean:2452](../../LinearSystems/LTIStability.lean#L2452)

```lean
theorem isAsymptoticallyStable_linear_of_tendsto_opNorm_two_expm (A : Matrix (Fin n) (Fin n) ℝ)
    (h : Tendsto (fun t => (lpNorm ℝ 2).opNorm (NormedSpace.exp ((t : ℝ) • A))) atTop (𝓝 0)) :
    IsAsymptoticallyStable (fun y => A *ᵥ y) Set.univ
```



### 26. The infinite-horizon observability Gramian solves the Lyapunov equation

- [ ] `lem:lyap-obsGramianInf` · [Gramian.lean:3516](../../LinearSystems/Observability/Gramian.lean#L3516)

```lean
theorem lyap_obsGramianInf {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (hA : IsHurwitz A) :
    Aᵀ * obsGramianInf A C + obsGramianInf A C * A = -(Cᵀ * C)
```



### 27. A Gaussian vector has finite second moments (Proposition 24.5)

- [ ] `lem:isGaussianVec-hasFiniteSecondMoments` · [LinearEstimation.lean:4748](../../LinearSystems/LinearEstimation.lean#L4748)

```lean
theorem IsGaussianVec.hasFiniteSecondMoments [IsProbabilityMeasure (volume : Measure Ω)]
    {x : Ω → Fin n → ℝ} {μ : Fin n → ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    (h : IsGaussianVec x μ S) : HasFiniteSecondMoments x
```



### 28. Its mean (Proposition 24.5)

- [ ] `lem:isGaussianVec-meanVec-eq` · [LinearEstimation.lean:4772](../../LinearSystems/LinearEstimation.lean#L4772)

```lean
theorem IsGaussianVec.meanVec_eq [IsProbabilityMeasure (volume : Measure Ω)]
    {x : Ω → Fin n → ℝ} {μ : Fin n → ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    (h : IsGaussianVec x μ S) : meanVec x = μ
```



### 29. Its covariance (Proposition 24.5)

- [ ] `lem:isGaussianVec-covMat-eq` · [LinearEstimation.lean:4796](../../LinearSystems/LinearEstimation.lean#L4796)

```lean
theorem IsGaussianVec.covMat_eq [IsProbabilityMeasure (volume : Measure Ω)]
    {x : Ω → Fin n → ℝ} {μ : Fin n → ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    (h : IsGaussianVec x μ S) : covMat x = S
```



## 5. Changed and removed public declarations

### Statements that changed

Each change removes a hypothesis or generalizes the index type. No caller lost anything.

- [ ] `eq_integral_exp_transpose_mul_mul_exp_of_lyapunov_eq` (LTIStability, Theorem 10.2): dropped `Pᵀ = P`.
  Every solution of the Lyapunov equation is the integral, not only the symmetric ones.
- [ ] `hasSum_transpose_pow_mul_mul_pow_of_isSchur` (LTIStability): dropped `Q.PosDef` and `Pᵀ = P`.
- [ ] `exists_eq_mul_jordanMatrix_mul_inv` (MatrixFunctions): dropped injectivity of the eigenvalue listing.
- [ ] `mem_spectrum_of_left_eigvec` (Controllability/Gramian): any finite index type instead of `Fin n`.
- [ ] `intervalIntegrable_mulVec_of_integrableOn` (IOStability): this is `TruncErrorEx.trb_intervalIntegrable_mulVec`,
  moved up from Realization and renamed. It replaces the bounded-input version `intervalIntegrable_mulVec_of_admissible`.
- [ ] `rank_eq_card_iff_vecMul` (moved from OutputRegulation to Controllability/Gramian) and
  `charpoly_toSquareBlock_eq_blk` (moved from Realization to Stabilizability): statements unchanged.

### Removed: 139 public helpers

None had a blueprint node or a `Reference: Pappas` line, and nothing uses them any more. Each was a copy, a special case, or a step of a
deleted proof. One deserves a look:

- [ ] `lyapunov_eq_solution_integral` (ContinuousTimeLQR) stated Theorem 10.2 as one four-part bundle. Its four parts are
  public in LTIStability, each with its own blueprint node.

The full list:

- **LTIStability.lean** (35): `ExpDecay`, `abs_expm_apply_eq_norm`, `abs_mul_apply_le_of_abs_le`, `abs_pow_apply_eq_norm_toℂ`, `abs_transpose_pow_mul_mul_pow_apply_le`, `complexify_pow`, `complexify_transpose`, `eq_of_quadForm_eq`, `exists_bound_pow_mulVec`, `exists_bound_pow_mulVec_of_genEigen`, `exists_defective_vec`, `expDecay_add`, `expDecay_complex`, `expDecay_genEigen`, `expDecay_mono`, `expDecay_sum`, `expDecay_zero`, `exp_smul_mulVec_of_eigen`, `exp_smul_mulVec_of_pow_mulVec_eq_zero`, `expm_entry_decay`, `expm_nat_mul`, `forall_of_genEigenvector`, `isODESolutionOn_linear_expm`, `lyapunov_unique_aux`, `matNorm2_one_le`, `matNorm2_pow_le`, `mem_spectrum_of_pow_sub_smul_mulVec_eq_zero`, `norm_complexify_pow_mulVec_apply_le`, `norm_exp_mulVec_apply_le`, `posDef_of_lyapunov_aux`, `pow_mulVec_of_mulVec_eq_smul`, `pow_sub_smul_apply`, `pow_succ_mulVec_of_sq_mulVec_eq_zero`, `stein_solution_of_pow_bound`, `tendsto_matNorm2_pow_of_stein`
- **Realization.lean** (8): `TruncErrorEx.trb_intervalIntegrable_mulVec`, `complexify_add`, `complexify_conjTranspose`, `complexify_neg`, `ker_transpose_eq_of_range_eq`, `mem_spectrum_of_mulVec_eq_smul_complex`, `norm_sq_le_dotProduct_self`, `obsMatrixN_eq_transpose_ctrbMatrixN`
- **LQG.lean** (8): `affine_moments`, `hasFiniteSecondMoments_add`, `integral_quad_trace`, `memLp_mulVec`, `placement_unique`, `qf_nonneg`, `stein_unique`, `tendsto_pow_zero_of_isSchur`
- **MatrixFunctions.lean** (23): `card_jordanBlocks_add_rank_pow`, `card_jordanBlocks_of_conj`, `exists_chains_span_of_nilpotent`, `exists_factor_jordanBlock_pow`, `isJordanChain_of_nilpotent_restrict`, `jordanBlock_eq_smul_one_add`, `jordanBlock_pow_eq_sum`, `jordanBlock_sub_smul_one`, `jordanBlock_zero_pow`, `jordanBlock_zero_pow_complex`, `jordanBlock_zero_pow_eq_zero`, `jordanMatrix_sub_smul_one_pow`, `monotone_finSigmaFinEquiv_symm_fst`, `mulVecLin_eq_toLinAlgEquiv'`, `nilpotent_chain_basis`, `pow_apply_mem_of_invariant`, `rank_blockDiagonal'_of_factor`, `rank_eq_card_of_eq_mul_of_mul_mul_eq_one`, `rank_jordanMatrix_sub_smul_one_pow`, `rank_sub_smul_one_pow_of_conj`, `sub_smul_one_pow_mulVec_of_mulVec_eq_smul`, `sum_ite_val_eq_dite`, `sum_smul_jordanBlock_zero_pow_apply`
- **OutputRegulation.lean** (6): `charpoly_complexify_eq_map_ofRealHom`, `expm_zero_matrix`, `forall_observableOn_iff_transpose`, `isDetectable_iff_isStabilizable_transpose`, `tendsto_expm_mulVec`, `tendsto_pow_mulVec_of_isSchur`
- **MatrixDecompositions.lean** (4): `charpoly_eq_mul_of_first_col_zero`, `exists_unitary_first_col_eigenvector`, `pow_apply_chain_eq_head`, `schur_triangularization_rclike`
- **Stabilizability.lean** (3): `charpoly_toSquareBlock_bool_eq_blk`, `idxSet_card`, `similarity_pow`
- **LTISolutions.lean** (3): `complexify_mul`, `complexify_one'`, `exp_jordanBlock`
- **LTVSolutions.lean** (1): `complexify_mulVec_ofReal`
- **KalmanFilter.lean** (4): `condDistrib_add_indep`, `crossCovMat_apply_eq_sub`, `isSchur_of_transpose`, `kfPred_snd_indep`
- **Controllability/Gramian.lean** (9): `dtState_eq`, `exists_jordanMatrix_conj_of_chains`, `genEigenspace`, `genEigenspace_eq_maxGenEigenspace`, `gen_eigenspace_decomposition`, `jordanIdx`, `jordan_chain`, `jordan_form`, `lyap_homog_eq_zero`
- **ContinuousTimeLQR.lean** (7): `eq_zero_of_lyap_hom`, `exists_lyap_feedback`, `expm_mulVec_tendsto_zero_of_isHurwitz`, `lqrStage_nonneg`, `lyapunov_eq_solution_integral`, `posSemidef_of_lyap`, `stage_feedback_eq`
- **InfiniteHorizonLQR.lean** (5): `eq_zero_of_stein_homog`, `exists_mulVec_eq_zero_of_rank_lt`, `exists_stein_solution`, `posDef_one_one`, `rank_lt_of_mulVec_eq_zero`
- **LTVStability.lean** (2): `integral_exp_neg_mul_sub_Ioi`, `iterate_mulVec`
- **IOStability.lean** (1): `intervalIntegrable_mulVec_of_admissible`
- **StochasticLQ.lean** (3): `isSchur_pow_bound`, `pow_conj_entry_le`, `tendsto_pow_conj_zero`
- **LinearEstimation.lean** (1): `measurable_ofReal_gaussianPdf`
- **Observers.lean** (9): `obsd_mem_spectrum`, `obse_dual`, `obsg_im_mulVec`, `obsg_re_mulVec`, `obsh_mem_spectrum_left`, `obsh_mem_spectrum_right`, `obsl_quad_gram`, `obsp_dual`, `tendsto_matNorm2_of_entries`
- **StateFeedback.lean** (7): `quadC`, `quadC_add`, `quadC_eq_of_symm`, `quadC_mul_left`, `quadC_mul_transpose`, `quadC_mul_transpose_self`, `quadC_neg`

## 6. Left open

- **Proof texts in the blueprint.** A few still describe the old argument, for example the Stein solution as a difference
  of two positive definite ones. They are correct proofs, but not the ones Lean now runs.
- **Duplicates kept.** `isGaussianVecPSD_moments` restates `IsGaussianVecPSD.moments` for LQG.
  `lqr_transpose_of_psd` and `transpose_eq_of_posSemidef` are the same fact. `entryCLM` still exists three times.
- **No public theorem** says that the output energy `∫ ‖C e^{At} x‖²` equals `xᵀ W_{o,∞} x`. Realization derives it from
  the controllability Gramian in three places.
- **Placement.** `trb_quad_lyap` is a general lemma inside the example namespace `TruncErrorEx`.
- **Not duplicates.** `truncation_hurwitz` looks like the semidefinite Lyapunov lemma but has different hypotheses, so it
  keeps its own proof.
- **Comments.** Some module comments still use names from the original project that never existed here
  (`wrapped by bellman`, `ihlqr_spec`).

## 7. Norms

`matNorm2`, `matNormInf`, `frobNorm`, `IsNorm` and `√(x ⬝ᵥ x)` are gone. The chapters use `lpNorm ℝ 2 x`, `opNorm` and
`opNormFromTo`, and Mathlib's Frobenius norm. The chapters needed these general lemmas about norms:

- [ ] `continuous` · [Defs.lean:454](../../Contraction/Norms/Defs.lean#L454): every norm of a finite-dimensional space is continuous
- [ ] `tendsto_zero_iff` · [Defs.lean:468](../../Contraction/Norms/Defs.lean#L468): `N (f a) → 0` iff `f a → 0`
- [ ] `isCompact_le` · [Defs.lean:483](../../Contraction/Norms/Defs.lean#L483): the closed balls of any norm are compact
- [ ] `lpNorm_top_eq_norm` · [Defs.lean:529](../../Contraction/Norms/Defs.lean#L529): `‖x‖_∞` is Mathlib's norm of `x`
- [ ] `norm_apply_le_lpNorm` · [Defs.lean:541](../../Contraction/Norms/Defs.lean#L541): `|xᵢ| ≤ ‖x‖_p`
- [ ] `norm_le_lpNorm` · [Defs.lean:553](../../Contraction/Norms/Defs.lean#L553): `‖x‖_∞ ≤ ‖x‖_p`
- [ ] `lpNorm_of_unique` · [Defs.lean:564](../../Contraction/Norms/Defs.lean#L564): with one entry, `‖x‖_p` is its modulus
- [ ] `opNormFromTo_zero` · [Defs.lean:769](../../Contraction/Norms/Defs.lean#L769): `‖0‖ = 0`
- [ ] `opNormFromTo_add_le` · [Defs.lean:785](../../Contraction/Norms/Defs.lean#L785): `‖A + B‖ ≤ ‖A‖ + ‖B‖`, rectangular
- [ ] `opNormFromTo_mul_le` · [Defs.lean:807](../../Contraction/Norms/Defs.lean#L807): `‖A B‖ ≤ ‖A‖ ‖B‖`, rectangular, any three norms
- [ ] `continuous_opNormFromTo` · [Defs.lean:826](../../Contraction/Norms/Defs.lean#L826): the induced norm is continuous in the matrix
- [ ] `opNorm_zero` · [Defs.lean:905](../../Contraction/Norms/Defs.lean#L905): square case
- [ ] `continuous_opNorm` · [Defs.lean:909](../../Contraction/Norms/Defs.lean#L909): square case
- [ ] `lpNorm_two_le_sqrt_card_mul_norm` · [WeightedNorm.lean:761](../../Contraction/Norms/WeightedNorm.lean#L761): `‖x‖₂ ≤ √n ‖x‖_∞`
- [ ] `norm_apply_le_opNormFromTo_lpNorm` · [WeightedNorm.lean:784](../../Contraction/Norms/WeightedNorm.lean#L784): `|bᵢⱼ| ≤ ‖B‖_{p→q}`
- [ ] `opNormFromTo_lpNorm_top` · [WeightedNorm.lean:804](../../Contraction/Norms/WeightedNorm.lean#L804): `‖B‖_∞` is the largest absolute row sum, rectangular
- [ ] `norm_mulVec_le_opNormFromTo_lpNorm_top` · [WeightedNorm.lean:850](../../Contraction/Norms/WeightedNorm.lean#L850): `‖B y‖_∞ ≤ ‖B‖_∞ ‖y‖_∞` with Mathlib's norm of vectors
- [ ] `opNormFromTo_lpNorm_top_le_sum` · [WeightedNorm.lean:864](../../Contraction/Norms/WeightedNorm.lean#L864): `‖B‖_∞ ≤ ∑ |bᵢⱼ|`
- [ ] `opNormFromTo_lpNorm_two_le` · [WeightedNorm.lean:882](../../Contraction/Norms/WeightedNorm.lean#L882): `‖B‖₂` is at most the Frobenius norm
- [ ] `opNorm_lpNorm_two_le_card_mul` · [WeightedNorm.lean:902](../../Contraction/Norms/WeightedNorm.lean#L902): `|aᵢⱼ| ≤ c` gives `‖A‖₂ ≤ n c`

Results whose statement changed by more than the notation:

- [ ] `svd_lpNorm_two_first_col` (was `svd_first_col_ne_zero`): the first column of `V` has norm 1, not only `≠ 0`.
- [ ] `summable_norm_apply_of_opNorm_two_lt_powRadius` and `isMatFunDefined_of_opNorm_two_lt_powRadius`: one statement over
  `ℝ` or `ℂ` each, in place of a real and a complex one.
- [ ] The Lyapunov bounds of the LTV chapter read `c₁ * lpNorm ℝ 2 x ^ 2 ≤ xᵀ P x ≤ c₂ * lpNorm ℝ 2 x ^ 2`.
- [ ] `IsISSWith` and `IsUniformBIBOGainBound` take norms (`VectorNorm`), no longer arbitrary functions. The sup-norm cases
  use `lpNorm ℝ ⊤`.
- [ ] `isCTSolutionOn_const_exp_bound` (OutputRegulation): same statement, but the constant in the proof is now `‖C‖₂`, not `∑ |cᵢⱼ|`.

Other names changed only in their norm part: `matNorm2` → `opNorm_two`, `matNormInf` → `opNorm_top`,
`sqrt_dotProduct` → `lpNorm_two`, and the blueprint labels with them.

## 8. Trajectories and the state transition matrix

`stateTransitionMatrix` no longer needs a continuous `A`: integrable between the times involved is enough. The definitions
did not change. New general lemmas:

- [ ] `IsTrajectoryOn.hasDerivWithinAt` · [Continuous.lean:794](../../Systems/Continuous.lean#L794): a trajectory on an interval has derivative `F(t, x(t), u(t))` at every time where the field along it is continuous
- [ ] `isTrajectoryOn_of_hasDerivWithinAt_off_countable` · [Continuous.lean:751](../../Systems/Continuous.lean#L751): continuous, with the right derivative off a countable set, and integrable field ⇒ trajectory
- [ ] `IsTrajectoryOn.dist_le_mul_exp_integral` · [Continuous.lean:1283](../../Systems/Continuous.lean#L1283): `‖x(t) - y(t)‖ ≤ ‖x(t₀) - y(t₀)‖ exp ∫ K` for a Lipschitz constant `K(t)` integrable in time
- [ ] `ContinuousLTV.IsTrajectoryOn.add` · [Continuous.lean:215](../Continuous.lean#L215): superposition, with no condition on the coefficients
- [ ] `ContinuousLTV.IsTrajectoryOn.const_smul` · [Continuous.lean:239](../Continuous.lean#L239): scalar multiples
- [ ] `IsIntegralSolution.norm_sub_le_mul_exp_integral` · [ODE_properties.lean:118](../../ODEs/ODE_properties.lean#L118): the same bound for integral solutions
- [ ] `IsIntegralSolution.eqOn_of_norm_sub_le` · [ODE_properties.lean:187](../../ODEs/ODE_properties.lean#L187): uniqueness, forward and backward in time
- [ ] `isIntegralSolution_stateTransitionMatrix` · [PeanoBaker.lean:174](../../ODEs/PeanoBaker.lean#L174): `Φ(t, t₀) = 1 + ∫ A(s) Φ(s, t₀) ds`, for `t` on either side of `t₀`
- [ ] `continuousOn_stateTransitionMatrix` · [PeanoBaker.lean:328](../../ODEs/PeanoBaker.lean#L328): `Φ(·, t₀)` is continuous
- [ ] `hasDerivWithinAt_integral_of_continuousWithinAt` · [Integrals.lean:208](../../Analysis/Integrals.lean#L208): a primitive is differentiable where the function is continuous
- [ ] `LocallyIntegrableOn.intervalIntegrable` · [Integrals.lean:178](../../Analysis/Integrals.lean#L178): locally integrable on an interval ⇒ integrable between any two of its points
- [ ] `integral_mul_pow_primitive` · [AbsolutelyContinuous.lean:418](../../Analysis/AbsolutelyContinuous.lean#L418): `∫ g Gᵏ = G^(k+1) / (k+1)` for the primitive `G` of an integrable `g`

Statements that changed:

- [ ] `hasDerivAt_stateTransitionMatrix` and `hasDerivAt_stateTransitionMatrix_snd` are now `hasDerivWithinAt_…`: `A` locally integrable on an interval, derivative at each time where `A` is continuous.
- [ ] `stateTransitionMatrix_mul` and `stateTransitionMatrix_mul_swap`: `A` integrable between the times, no longer continuous on `ℝ`.
- [ ] `norm_peanoBakerTerm_le`, `summable_peanoBakerTerm`, `norm_stateTransitionMatrix_le`: `A` integrable, with `|∫ ‖A‖|` in place of `M |t - t₀|`. They no longer cover an `A` that is bounded but not measurable.
- [ ] `continuous_peanoBakerTerm` is now `continuousOn_peanoBakerTerm`: `A` integrable between `t₀` and `t₁`.
- [ ] `ODE_solution_unique_linear`: integral solutions on a segment, `L` integrable; was classical solutions on all of `ℝ`, `L` continuous.
- [ ] `IsIntegralSolution.norm_sub_le_mul_exp`: the hypotheses `0 ≤ K` and `a ≤ b` are gone.
- [ ] `IsPiecewiseContinuousOn.intervalIntegrable`: values in any normed space; was `ℝ`.

## 9. Linear systems with locally integrable coefficients

The theory of `ẋ = A(t) x + B(t) u(t)` now assumes only that `A` and `t ↦ B(t) u(t)` are locally integrable on
the interval considered. It was `A`, `B` and `u` continuous on all of `ℝ`. New lemmas:

- [ ] `isTrajectoryOn_forcedResponse` · [CtsLTV.lean:155](../Solutions/CtsLTV.lean#L155): the forced response is a trajectory on every interval containing `t₀`, before and after `t₀`
- [ ] `ContinuousLTV.IsTrajectoryOn.eqOn` · [CtsLTV.lean:217](../Solutions/CtsLTV.lean#L217): two trajectories under the same input that agree at one time agree everywhere, in both directions of time
- [ ] `ContinuousLTV.IsTrajectoryOn.intervalIntegrable_input` · [CtsLTV.lean:236](../Solutions/CtsLTV.lean#L236): along a trajectory, `B u` is integrable
- [ ] `isForwardCompleteOn` · [CtsLTV.lean:321](../Solutions/CtsLTV.lean#L321): linear systems are forward complete, for any input
- [ ] `forcedResponse_zero` · [CtsLTV.lean:125](../Solutions/CtsLTV.lean#L125): with `u = 0` the forced response is `Φ(t, t₀) x₀`
- [ ] `IsTrajectoryOn.isIntegralSolution` · [Continuous.lean:381](../../Systems/Continuous.lean#L381): a trajectory satisfies the integral equation from any time, forward and backward
- [ ] `continuousOn_stateTransitionMatrix_snd` · [PeanoBaker.lean:351](../../ODEs/PeanoBaker.lean#L351): `Φ(t, ·)` is continuous
- [ ] `AbsolutelyContinuousOnInterval.integral_eq_sub_of_ae_hasDerivAt` · [AbsolutelyContinuous.lean:385](../../Analysis/AbsolutelyContinuous.lean#L385): an absolutely continuous curve is the integral of its almost-everywhere derivative, in a Banach space
- [ ] `AbsolutelyContinuousOnInterval.clm_apply` · [AbsolutelyContinuous.lean:236](../../Analysis/AbsolutelyContinuous.lean#L236): `φ(t) g(t)` is absolutely continuous when `φ` and `g` are
- [ ] `IntervalIntegrable.continuousOn_clm_apply` · [Integrals.lean:141](../../Analysis/Integrals.lean#L141): `φ(t) g(t)` is integrable for `φ` continuous and `g` integrable
- [ ] `IntervalIntegrable.clm_apply_continuousOn` · [Integrals.lean:160](../../Analysis/Integrals.lean#L160): the same for `φ` integrable and `g` continuous
- [ ] `IntervalIntegrable.locallyIntegrableOn_uIcc` · [Integrals.lean:189](../../Analysis/Integrals.lean#L189): integrable between `a` and `b` ⇒ locally integrable on the segment
- [ ] `IntervalIntegrable.logNorm` · [LogNormBounds.lean:62](../Solutions/LogNormBounds.lean#L62): `μ(A(t))` is integrable when `A` is
- [ ] `IsHurwitz.exists_norm_toCLM_exp_le` · [Hurwitz.lean:398](../Stability/Continuous/Hurwitz.lean#L398): `‖e^{At}‖ ≤ k e^{-γt}` for `A` Hurwitz, in the sup norm

Statements that changed:

- [ ] **LTI systems act on `X → ℝ`**, no longer on `EuclideanSpace`: `ContinuousLTI.toLTV`, its trajectories, `e^{At}` formulas and
  Theorems 8.1 and 8.2. Norms of states are sup norms there; asymptotic and exponential stability do not depend on the norm.
  The companion form (`SystemModels.lean`) follows: `![u t]` in place of `!₂[u t]`.
- [ ] `isTrajectoryOn_homogeneousResponse`, `eq_homogeneousResponse_of_isTrajectoryOn`, `eq_forcedResponse_of_isTrajectoryOn`: on any
  interval containing both times; `B` and `u` need no hypothesis for the last one.
- [ ] `isForwardComplete_zeroInput` is now `isForwardCompleteOn`, and `hasUniqueSolutions_zero` is `hasUniqueSolutions`: any input, not only zero.
- [ ] `stateTransition_comp`, `stateTransition_mul`: `A` integrable between the times.
- [ ] `hasDerivAt_stateTransition(_snd)`: `A` locally integrable, continuous at the time of the derivative only.
- [ ] `continuous_stateTransition(_snd)` are now `continuousOn_…`.
- [ ] Coppel's inequalities and the forced-response bounds (`LogNormBounds.lean`): `A` and `B u` integrable on `[t₀, t]`. The lower inequality has a
  new, shorter proof: run the system backward and apply the upper one.
- [ ] `diniDerivRight_norm_le`, `deriv_log_norm_le_logNorm`: continuity of `A` and `B u` at the time `t` only.
- [ ] `limsup_norm_trajectory_le_of_const`: no hypothesis on `B` and `u` besides boundedness of `‖B u‖`.
- [ ] All of `LyapunovLTV.lean`: `A` locally integrable on `[0, ∞)`.
- [ ] `ContinuousLTI.isTrajectory` is now `isTrajectoryOn`: `u` locally integrable on an interval. `eq_exp_of_isTrajectoryOn`: any interval.
- [ ] `Matrix.toCLM`: rectangular matrices.

Deleted, being special cases: `isTrajectory_homogeneousResponse`, `isTrajectory_forcedResponse` (the interval `ℝ`), and
`isIntegralCurve_forcedResponse` (with continuous data a trajectory is a classical solution, `isTrajectory_iff_isIntegralCurve`).
The differential Lyapunov equation keeps continuous `A` and `Q`, because it states a derivative at every time.

## 10. One state transition matrix

George's second copy of the state transition matrix is gone: `stm`, `peanoBaker`, `matPeanoBakerTerm` and the entrywise
integral `matIntegral`. Everything uses `stateTransitionMatrix`, `peanoBakerTerm` and `∫ s in a..b, A s`. New or more general:

- [ ] `tendstoUniformlyOn_sum_peanoBakerTerm` · [PeanoBaker.lean:171](../../ODEs/PeanoBaker.lean#L171): the Peano–Baker series converges uniformly between `t₀` and `t₁`, for `A` integrable there (was: piecewise continuous, `t₀ ≤ t₁`)
- [ ] `commute_intervalIntegral` · [Integrals.lean:232](../../Analysis/Integrals.lean#L232): an element commuting with every value of `f` commutes with `∫ f`, in a Banach algebra
- [ ] `IsPiecewiseContinuousOn.locallyIntegrableOn` · [LTVSolutions.lean:225](../LTVSolutions.lean#L225): piecewise continuous on an interval ⇒ locally integrable there
- [ ] `isPiecewiseContinuousOn_sum` · [LTVSolutions.lean:1292](../LTVSolutions.lean#L1292): finite sums of piecewise continuous functions
- [ ] `peanoBakerTerm_eq_pow_of_commute` · [LTVSolutions.lean:1380](../LTVSolutions.lean#L1380): in the commuting case `P_k(t, t₀) = (∫ A)^k / k!`, now in a Banach algebra
- [ ] `eq_of_hasDerivWithinAt_zero` · [LTVSolutions.lean:984](../LTVSolutions.lean#L984), `integral_pwc_local` · [LTVSolutions.lean:1163](../LTVSolutions.lean#L1163): values in a Banach space, were real-valued

Statements that changed: `isUnit_det_stateTransitionMatrix` and `inv_stateTransitionMatrix` (were `isUnit_det_stm`, `inv_stm`) take
the interval and the times as implicit arguments. Every other name with `stm` or `matIntegral` in it now has `stateTransitionMatrix` or
`integral`; the eight theorems about `∫_t^∞ Φᵀ Q Φ` are named `lyapunovIntegral…` / `lyapunovIntegrand…`.

Deleted: `exp_matIntegral_self_mulVec` (`e^0 x₀ = x₀`), and the copies of `stateTransitionMatrix_self`, `stateTransitionMatrix_mul`,
`hasDerivWithinAt_stateTransitionMatrix`, `continuousOn_stateTransitionMatrix_snd`, `hasDerivWithinAt_stateTransitionMatrix_snd` and
`stateTransitionMatrix_const`.
