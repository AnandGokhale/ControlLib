# Book port: technical debt

Things the mechanical port of George Pappas's LinearSystems into ControlLib left on purpose, to come
back to. Each item names the chapter, what was decided, why, and what fixing it means.

Policy (2026-12-14): port every chapter with its blueprint first and record each duplication here as
it is incurred; none is fixed until all chapters are ported. All 26 chapters were ported by
2026-12-15; the cleanup starts now.

Paths below are relative to `ControlLib/` (e.g. `LinearSystems/LQG.lean`). The chapter maps
`chNN.md` in this folder record where every book result went. These notes moved here from the
`library_merge` repo on 2026-12-15.

## Difficulty audit (2026-12-15)

Classified by the work involved, from reading this file plus spot checks (no proofs attempted).
**Easy:** a bridge from an existing Mathlib/ControlLib fact, or moving or deleting a helper, little
downstream. **Medium:** a real bridge proof or restatement rippling through a few modules; standard
maths. **Hard:** new theory in ControlLib, or a redefinition many chapters build on.

**Cross-cutting, Medium (high volume): private copies.** Private declarations are not importable,
so later chapters carry their own copies of earlier bundles: 143 names are declared in more than
one file under `LinearSystems/`, ~300 extra copies (rough; some are legitimate same names in
different namespaces). Worst: `LQG` 54, `KalmanFilter` 45, `Controllability/Gramian` 42,
`StochasticLQ` 38, `Observers` 30. Fix: rewrite later proofs to use the public parts of each
chapter. Mechanical; suits one module at a time.

**Easy**
- 2: `frobNorm A = ‖A‖` (Frobenius).
- 6: `dotProduct_self_nonneg_real` → `dotProduct_self_star_nonneg`; derive `exp_jordanBlock` from
  `Matrix.exp_jordanBlock`; the nine `expm_*` helpers → Mathlib; one public `entryCLM` (3 copies).
- 8: `exists_Icc_mem_nhdsWithin_real`, `complexify_mulVec_ofReal` from ControlLib's;
  `IsPiecewiseContinuous` as `IsPiecewiseContinuousOn (Ici t₀)`.
- 9: `lieDeriv` = inline `fderiv` (by definition); bridge `IsODESolutionOn` ↔
  `IsIntegralCurveOn ∧ MapsTo`.
- 14: `matNormInf M = ‖M‖` (linfty; both are the max row sum), then delete its five helpers;
  `IsNorm` → `VectorNorm`.
- 17: move `ccf_charpoly` next to `Matrix.companion`, nilpotence lemmas to `MatrixAlgebra/`.
- 18: derive `isHurwitz_iff_tendsto_expm_mulVec`, `tendsto_of_rec_iff_isSchur` from ControlLib's;
  make the semidefinite Lyapunov lemma public once (item 16's `truncation_hurwitz` follows).
- 20: derive `expm_osc` and the three re-stated helpers; delete the duplicate `complexify_add`;
  add the two Theorem 19.3 corollary nodes.
- 21: George's matrix helpers (`lqr_dot_swap`, …) → Mathlib.
- 23: drop the duplicate `eq_zero_of_integral_eq_zero`.
- 26: bridge `kfRic A C W V S = riccatiStep Aᵀ Cᵀ W V S` (checked: equal up to `Aᵀᵀ = A` and
  `add_comm`); discrete-time duality `IsDetectableDT A C ↔ IsStabilizableDT Aᵀ Cᵀ`.
- 27: closed loop on `Fin n ⊕ Fin n` (drop `reindex finSumFinEquiv`).

**Medium**
- Private copies (above).
- 2: `matNorm2 A = ‖A‖` (L2 operator norm), restate the SVD results and the chapter 10–11 bounds;
  unblocks ControlLib's `toEuclideanCLM` bounds.
- 3: `matFun` = conditional `tsum`, then `abbrev` (breaks unfolding proofs; low value).
- 4a: one copy of the ~20 Jordan helpers (make `Jordan.lean`'s public, delete George's; check the
  statements match exactly).
- 5: derive George's two Schur statements from `Matrix.schur_triangularization`.
- 8: `matIntegral M a b = ∫ s in a..b, M s`; reconcile ℤ-time `dtSTM` with ℕ-time
  `discStateTransitionMatrix`.
- 10: `isLyapunovStableDT_linear_iff` from `exists_bound_pow_iff`; `jacX` → `fderiv`/`HasJacobianAt`.
- 12 (LTI): restate the LTI chapters on `ContinuousLTI`/`DiscreteLTI`; mechanical per chapter but
  touches every public statement and node.
- 13: real PBH from `isControllable_iff_hautus` (real-to-complex rank transfer); `dtState` =
  `discForcedResponse`; `reachOp` as a CLM on `Lp 2`.
- 14: unify the two BIBO input classes.
- 15: `unobservableSubspace` from ℂ to any field (Cayley–Hamilton).
- 16: bridge `IsHSV` to `LinearMap.singularValues`; `algMult`/`geoMult` restatement; drop
  `hgap`/`hr0` (the proofs use them now, so this is proof work).
- 18/19: observability by duality from chapter 13 (`obsGramian_eq_gramian`); canonical form via
  `ContinuousLTI.companion`; LTV observer results on `stateTransitionMatrix`.
- 21/22/24: trajectories through `DiscreteSystem.trajectoryFrom`.
- **22/24/27: one Stein lemma with PSD forcing** next to ControlLib's discrete Lyapunov theorems;
  replaces four re-proofs (chapters 21, 23, 25, 26).
- 22: `IsExponentiallyStableDT` → ControlLib's notion.
- 23: `P_K` equations via `ContinuousLyapunovEquation`; real "Hurwitz ⇒ unique Lyapunov solution".
- 25: derive chapter 24's conditioning from chapter 25's.
- 26: `kfRic` as an `abbrev`; `steady` parts from chapter 21; `observerPred` via chapter 18.
- 27: `kfPredCov`/`kfFiltCov` as components of `kfPred`/`kfFilt`.

**Hard**
- **8 (keystone): ControlLib's `stateTransitionMatrix` from `Continuous A` on ℝ to
  piecewise-continuous (locally integrable) `A` on an interval.** Items 1, 9, 11, 12 (LTV) and
  14 (ISS) wait on it.
- 1: existence for locally integrable `u`; derive chapter 7, retire `IsCTSolutionOn`/`finalState`
  (the bridge alone is Medium).
- 9: bridge George's six stability notions to ControlLib's (first exit, continuation, `t₀`-to-0
  shift); strengthen ES ⇒ AS and LaSalle.
- 11: LTV stability in ControlLib's notions (after 8).
- 4b: George's Jordan layout and `geoMult`/`algMult` counts from `Matrix.jordan_form`.
- 15: George's `kalZ` as an instance of `KalmanDecomposition`; arbitrary complements.
- 24: moments through Mathlib `MemLp`/`covariance` (core definitions under four chapters, ~34k
  lines).
- 25: one Gaussian notion (`HasGaussianLaw`) across chapters 24–26.

**Suggested order:** the Easy batch; then the PSD Stein lemma, `matNorm2 = ‖A‖`, and the
private-copy cleanup; then item 8 as its own project. Items 24–25 are self-contained and optional
(George's definitions are correct, just not Mathlib's).

**Lint:** CI runs `lake lint` (batteries `unusedArguments`), which `lake build --wfail` does not
catch. Run it locally after each change. Dropping an unused instance often leaves the same
instance unused in its callers, so iterate until clean.

The open systems-design decisions of the dropped 2026-12-08 merge (B1–B13 in `Compat/REPORT.md`,
Q2–Q10 in `LinearSystems-dedup.md`) are at tag `merged-2026-12-08` of the `library_merge` repo.

## 1. Two solution notions for continuous-time linear systems (chapter 7, decided 2026-12-14)

**What:** chapter 7 keeps George's classical solutions, `IsCTSolutionOn A B t₀ u x` (continuous on
`[t₀, ∞)`, with derivative `Ax + Bu` at every `t ≥ t₀` where the piecewise-continuous input `u` is
continuous), on `Fin n → ℝ` with matrices. ControlLib's own notion is the Carathéodory
`ContinuousLTI.IsTrajectoryOn` / `ContinuousLTV.IsTrajectoryOn` (integral form) on
`EuclideanSpace`, with operators.

**Why:** restating chapter 7 with ControlLib's notion would need a new existence theorem for
piecewise-continuous inputs and `EuclideanSpace` coercions in every statement, so George's proofs
could not be copied. The user chose to keep George's solutions (2026-12-14) and record this.

**Consequences now:**
- ControlLib has two statements of variation of constants: George's `variation_of_constants` /
  `forced_t0` / `response` (classical, piecewise-continuous `u`) and ControlLib's
  `ContinuousLTI.isTrajectory`, `ContinuousLTV.eq_forcedResponse_of_isTrajectoryOn`
  (Carathéodory, `Continuous u` on all of `ℝ`). ControlLib's are weaker in the input class.
- Two forced-response formulas: George's `finalState A B t x₀ u` (matrices) and ControlLib's
  `ContinuousLTV.forcedResponse` (operators; `ContinuousLTI.forcedResponse_toLTV` gives the
  closed form).
- George's sampled-data results (`sampled`, zero-order hold) use the classical notion. The
  Carathéodory notion itself covers held (discontinuous) inputs; only ControlLib's current
  forced-response theorems assume `Continuous u`, so they do not yet apply.

**Note:** the Carathéodory notion is the more general one (locally integrable inputs and
coefficients); George's classical solutions with piecewise-continuous data are a special case. The
fix is to weaken the hypotheses of ControlLib's theorems, not to reconcile two frameworks.

**To fix:**
1. Bridge lemma: for piecewise-continuous `u`, `IsCTSolutionOn A B t₀ u x` ↔ the corresponding
   `ContinuousLTI.IsTrajectoryOn sys u x (Set.Ici t₀)` (classical ⇒ Carathéodory by
   `integral_eq_of_hasDerivAt_off_countable_of_le` on each `[a, b]`; converse by
   `IsTrajectoryOn.continuousOn` and the fundamental theorem of calculus where `u` is continuous).
2. Strengthen ControlLib's existence (`ContinuousLTI.isTrajectory`) and uniqueness
   (`eq_forcedResponse_of_isTrajectoryOn`) from `Continuous u` to locally integrable `u`
   (uniqueness is already available through `ContinuousSystem.hasUniqueSolutions_of_lipschitz`).
3. Then derive George's chapter 7 statements from ControlLib's and make `IsCTSolutionOn` /
   `finalState` private or remove them. Later chapters (13, 14 use `finalState`) follow.

## 2. Matrix 2-norm and Frobenius norm defined twice (chapter 4)

**What:** George's `matNorm2` and `frobNorm` (`LinearSystems/SingularValueDecomposition.lean`) are
public definitions with blueprint nodes. Mathlib already has both norms as scoped instances
(`Matrix.Norms.L2Operator`, `Matrix.Norms.Frobenius`). The SVD results `svd_matNorm2_eq`,
`svd_frobNorm_eq` and `svd_matNorm2_attained` are stated with George's.

**To fix:** prove `matNorm2 A = ‖A‖` (L2 operator norm) and `frobNorm A = ‖A‖` (Frobenius norm),
restate the SVD results with Mathlib's norms, then make the two definitions private or remove them.

## 3. Function of a matrix (chapter 6)

**What:** George's `matFun c A` and `IsMatFunDefined c A` (`LinearSystems/MatrixFunctions.lean`)
are the same notion as Mathlib's `∑'[SummationFilter.conditional ℕ] k, c k • A ^ k`. Mathlib has no
definition by that name, so this duplicates an expression, not a definition. Kept on 2026-12-14 to
copy George's proofs.

**To fix:** prove `matFun c A = ∑'[SummationFilter.conditional ℕ] k, c k • A ^ k` and turn `matFun`
into an `abbrev` for it.

## 4. The Jordan form is proved twice (chapters 4 and 6)

**What:** ControlLib had a Jordan form before the port: `MatrixAlgebra/Jordan.lean`, namespace
`Matrix`, public `Matrix.jordan_form` (any index type, `T : GL n ℂ`, `T A T⁻¹ = jordanMatrix μ k e`),
with its helpers private in `JordanFormProof`. The port brought George's own proof again:

- `LinearSystems/MatrixDecompositions.lean` (chapter 4): public `IsJordanChain`,
  `linearIndependent_of_chain`, `pow_apply_chain_eq_head`; private `jordan_chain`. `Jordan.lean`
  has private copies of the same names.
- `LinearSystems/MatrixFunctions.lean` (chapter 6): private `jordan_form` and
  `exists_jordanMatrix_conj_of_chains`, and about 20 public helpers with the same names as private
  ones in `Jordan.lean`: `nilpotent_chain_basis`, `exists_chains_span_of_nilpotent`,
  `isJordanChain_of_nilpotent_restrict`, `jordanBlock_eq_smul_one_add`, `jordanBlock_pow_eq_sum`,
  `jordanBlock_sub_smul_one`, `jordanBlock_zero_pow`, `jordanBlock_zero_pow_eq_zero`,
  `jordanMatrix_sub_smul_one_pow`, `exists_factor_jordanBlock_pow`,
  `card_jordanBlocks_add_rank_pow`, `rank_blockDiagonal'_of_factor`,
  `rank_eq_card_of_eq_mul_of_mul_mul_eq_one`, `rank_jordanMatrix_sub_smul_one_pow`,
  `rank_sub_smul_one_pow_of_conj`, `sum_ite_val_eq_dite`, `sum_smul_jordanBlock_zero_pow_apply`.
- Chapter 7 (in progress): new public helper `exists_eq_mul_jordanMatrix_mul_inv` in
  `MatrixFunctions.lean`, George's block layout `finSigmaFinEquiv.trans (finCongr h)` with
  eigenvalues from an injective listing of the spectrum. It is a special case of
  `Matrix.jordan_form`.

**Why:** George's chapter 6 statements need the `Fin` block layout, the spectrum listing and the
multiplicity counts (`geoMult`, `algMult`), which `Matrix.jordan_form` does not give, so his proof
came along whole.

**To fix:** make the `Jordan.lean` helpers public (one copy), derive George's layout version and the
multiplicity counts from `Matrix.jordan_form` plus those helpers, and delete the copies in
`MatrixFunctions.lean` and `MatrixDecompositions.lean`.

## 5. Schur triangularization is proved twice (chapter 4)

**What:** `schur_triangularization_of_charpoly` and `schur_triangularization_of_charpoly_real`
(`LinearSystems/MatrixDecompositions.lean`, George's statement and proof) next to ControlLib's
`Matrix.schur_triangularization` (`MatrixAlgebra/Triangularization.lean`). The helper
`exists_unitary_first_col_eigenvector` is public in `MatrixDecompositions.lean` and private in
`Triangularization.lean`.

**To fix:** derive George's statements from `Matrix.schur_triangularization` and delete his proof
and the duplicated helper.

## 6. Small duplicated helpers

- `dotProduct_self_nonneg_real`: public in `LinearSystems/SingularValueDecomposition.lean`
  (namespace `LinearSystems`) and in `MatrixAlgebra/BlockForms.lean` (namespace `Lure`). Mathlib's
  `dotProduct_self_star_nonneg` covers it (`star` is the identity on `ℝ`); keep one or use Mathlib's.

- `exp_jordanBlock` (chapter 7): George's `LinearSystems.exp_jordanBlock` (`t : ℝ`, cast to `𝕂`) in
  `LinearSystems/LTISolutions.lean` is a special case of ControlLib's `Matrix.exp_jordanBlock`
  (`t : 𝕂`, `MatrixAlgebra/Jordan.lean`). Derive George's from it, or use it directly.
- George's matrix-exponential helpers (chapter 7, public in `LTISolutions.lean`): `continuous_expm`,
  `expm_zero`, `hasDerivAt_expm`, `expm_commute`, `expm_add`, `expm_mul_expm_neg`,
  `expm_similarity`, `isUnit_det_expm`, `det_expm` repeat Mathlib/ControlLib facts about
  `exp (t • A)` (`NormedSpace.exp_continuous`, `hasDerivAt_exp_smul_const`,
  `Matrix.exp_add_of_commute`, `Matrix.exp_conj'`, `Matrix.isUnit_exp`, `det_exp_eq_exp_trace`).
  Make them private or replace their uses.
- `entryCLM` (chapter 7): private in `LTISolutions.lean` and in
  `Stability/Continuous/LyapunovEquation.lean`. One public copy would serve both.

How this list was made (2026-12-14): every declaration name in the ported files was checked
against the rest of ControlLib, plus the duplicates already recorded in the chapter files. A
duplicate under a different name and with no note in the chapter files would not show up.

## 8. LTV state transition matrices and solutions (chapter 8, 2026-12-14)

**What:** `LinearSystems/LTVSolutions.lean` keeps George's chapter 8 definitions, because
ControlLib's LTV theory needs `Continuous A` on all of `ℝ` and George's takes `A` piecewise
continuous on an interval:

- A third solution notion (after item 1): `IsLTVSolutionOn`, `IsLTVForcedSolutionOn`,
  `IsLTVMatSolutionOn` (classical, on a set `I`), next to `IsCTSolutionOn` (chapter 7) and
  ControlLib's Carathéodory `ContinuousLTV.IsTrajectoryOn`.
- `stm` / `peanoBaker` / `matPeanoBakerTerm` are the same series as ControlLib's
  `stateTransitionMatrix` / `peanoBakerTerm` (`ODEs/DefsPeanoBaker.lean`). George's helpers
  `stm_self`, `peanoBaker_self`, `stm_mul_stm`, … repeat `stateTransitionMatrix_self`,
  `stateTransitionMatrix_mul`, … in the stronger setting.
- `dtSTM` (ℤ time) vs ControlLib's `discStateTransitionMatrix` (ℕ time).
- `IsPiecewiseContinuousOn` (any set, any codomain) vs chapter 7's `IsPiecewiseContinuous` (a ray,
  vector values); the latter is the special case.
- `matIntegral` (entrywise) vs Mathlib's `∫ s in a..b, M s`.
- `exists_Icc_mem_nhdsWithin_real` vs ControlLib's `exists_Icc_mem_nhdsWithin`.
- `complexify_mulVec_ofReal`: public in `LTVSolutions.lean`, private in `MatrixAlgebra/Jordan.lean`.

**To fix:** generalize ControlLib's `stateTransitionMatrix` lemmas from `Continuous A` to
piecewise-continuous (locally integrable) `A` on an interval, then derive George's statements from
them and make `stm` an abbreviation of `stateTransitionMatrix`. Prove `matIntegral M a b =
∫ s in a..b, M s` for interval-integrable `M` and drop `matIntegral`. Reindex `dtSTM` to ℕ or
generalize `discStateTransitionMatrix` to ℤ. State `IsPiecewiseContinuous` as
`IsPiecewiseContinuousOn (Ici t₀)`. Merge the solution notions with item 1.

## 9. Lyapunov stability notions (chapter 9, 2026-12-14)

**What:** `LinearSystems/LyapunovStability.lean` keeps George's chapter 9 definitions for the
results where ControlLib's are weaker:

- A second set of continuous-time stability notions: `IsLyapunovStable`, `IsAsymptoticallyStable`,
  `regionOfAttraction`, `IsGloballyAsymptoticallyStable`, `IsExponentiallyStable`,
  `IsGloballyExponentiallyStable` (classical solutions inside `D`, from `t = 0`, Euclidean norm,
  existence of solutions on `[0, ∞)` built in), next to ControlLib's `StableOn`,
  `LocallyAsymptoticallyStableOn`, `ContinuousSystem.regionOfAttraction`,
  `GloballyAsymptoticallyStable`, `LocallyExponentiallyStable`, `GloballyExponentiallyStable`
  (Carathéodory trajectories, every `t₀ ≥ 0`, no existence in stable / ES). The two
  `regionOfAttraction`s share a name and differ when `D ≠ ℝⁿ`.
- A fourth solution notion `IsODESolutionOn` (after item 1 and item 8); it is exactly Mathlib's
  `IsIntegralCurveOn x (fun _ => f) I ∧ MapsTo x I D`, conjuncts reordered.
- `lieDeriv` (= inline `fderiv ℝ V x (f x)`, ControlLib `lieDerivative_const`),
  `IsRadiallyUnbounded` (≈ `Tendsto V (cobounded _) atTop`), `IsPosInvariantSet`
  (≈ `IsForwardInvariantWithin` plus existence).
- George's ODE continuation helpers (`exists_solution_Icc_mem_closedBall`,
  `eqOn_Icc_of_locallyLipschitzOn`, `solution_Icc_glue`, `exists_solution_Ici_of_forall_mem_compact`,
  …) repeat ControlLib `Systems/Continuous.lean` and Mathlib; `le_exp_mul_of_deriv_le_neg_mul`
  repeats `le_mul_exp_of_diniDerivRight_le`; `hasDerivWithinAt_comp_of_isODESolutionOn` repeats
  `IsIntegralCurveOn.hasDerivWithinAt_lieDerivative`.

**To fix:** (1) bridge lemmas, one per notion, under `D` open, `0 ∈ D`, `f` locally Lipschitz on
`D`: George's notion ↔ ControlLib's notion plus forward completeness near 0 (first exit from a
ball inside `D`, uniqueness, continuation, a `t₀`-to-0 shift for autonomous systems, which
ControlLib's `Stability/Continuous/Defs.lean` docstring promises but does not state);
(2) strengthen ControlLib's ES ⇒ AS to drop global forward completeness, its Lyapunov stability
and exponential theorems to also give forward completeness near 0, and its LaSalle corollaries to
`LocallyLipschitzOn` with a constructed sublevel set; (3) then derive George's statements and
remove his notions; `IsODESolutionOn` becomes an abbreviation of the Mathlib pair.

## 10. LTI stability (chapter 10, 2026-12-14)

**What:** `LinearSystems/LTIStability.lean` adds, next to ControlLib's equivalents:

- George's discrete-time notions `IsLyapunovStableDT`, `IsAsymptoticallyStableDT` (on `D`, from
  `t = 0`, Euclidean norm) next to ControlLib's `DiscreteSystem.Stable`,
  `LocallyAsymptoticallyStable` on `DiscreteLTI` (`DiscreteSystem` trajectories, sup norm).
  `isLyapunovStableDT_linear_iff` re-proves ControlLib's `Matrix.exists_bound_pow_iff` in that
  notion.
- `jacX` (Jacobian in `x` of `f(x, u)`) next to ControlLib's `HasJacobianAt` and inline `fderiv`.
- `ExpDecay`, a copy of `entryCLM` (ControlLib's is private), `transposeCLM`.
- George's LTI growth helpers, of which `MatrixAlgebra/Jordan.lean` already has private copies;
  the Lyapunov-integral helpers (`lyapunov_integral_aux`, `lyapunov_unique_aux`) next to
  `ContinuousLTV.lyapunovIntegral` / `IsHurwitz.exists_posDef_unique_solution_continuous_lyapunov`.
- All matrix norms are `matNorm2` (item 2), which blocks reusing ControlLib's
  `toEuclideanCLM`-norm bounds (`IsHurwitzWithRate.exists_norm_toEuclideanCLM_exp_le`).

**To fix:** after items 2 and 9: bridge George's DT notions to `DiscreteSystem`'s (for linear
`f` they coincide up to the norm), derive `isLyapunovStableDT_linear_iff` from
`exists_bound_pow_iff`, replace `jacX` by `fderiv`/`HasJacobianAt`, make `entryCLM` public in one
place, and replace the growth helpers by ControlLib's.

## 11. LTV stability (chapter 11, 2026-12-14)

**What:** `LinearSystems/LTVStability.lean` keeps George's LTV stability notions
(`IsLyapunovStableLTV`, `IsUniformlyStableLTV`, `IsAsymptoticallyStableLTV`,
`IsUniformlyAsymptoticallyStableLTV`, `IsUniformlyExponentiallyStableLTV`,
`IsExponentiallyStableLTV`; classical solutions `IsLTVSolutionOn` on `[t₀, ∞)`, Euclidean norm,
`A` piecewise continuous) next to ControlLib's `ContinuousSystem.Stable`, `UniformlyStable`,
`LocallyAsymptoticallyStable`, `UniformlyAsymptoticallyStable`, `GloballyExponentiallyStable` on
`ContinuousLTV.toContinuousSystem.zeroInput` (Carathéodory trajectories, operator `A`, every
bridge to `Φ` assuming `Continuous s.A` on `ℝ`); and the discrete-time `IsUniformlyStableDTLTV`,
`IsUniformlyExponentiallyStableDTLTV` (ℤ time, `dtSTM`, `matNorm2`) next to
`DiscreteSystem.UniformlyStable`, `GloballyExponentiallyStable` with
`discStateTransitionMatrix` (ℕ time, sup norm). George's quadratic-form Lyapunov theorems
duplicate in spirit ControlLib's `IsUniformLyapunovFunction` / `DifferentialLyapunovEquation`
route (which needs `P` two-sided `C¹`, locally Lipschitz `V`, an equality Lyapunov equation).

**To fix:** generalize ControlLib's LTV bridges (`LyapunovLTV.lean`) from `Continuous s.A` to
piecewise continuity on `[0, ∞)`, together with item 8 (classical ↔ Carathéodory solutions,
`stm` ↔ `stateTransition`) and item 2 (norms); unify `dtSTM` with `discStateTransitionMatrix`;
then derive George's statements in ControlLib's notions and remove his.

## 12. Results stated on matrices, not on system notions (user decision, 2026-12-14)

**What:** the ported chapters state results on raw matrices `A B C D` (George's form), e.g.
`ControllableOn A B T`, `IsBIBOStable A B C D`. The user prefers statements on ControlLib's system
notions (`s : ContinuousLTI X U Y ℝ`, `DiscreteLTI`, and for LTV results `ContinuousLTV` /
`DiscreteLTV`), e.g. `s.ControllableOn T ↔ (s.gramian T).PosDef`.

**Decision (2026-12-14):** finish integrating Pappas's code through chapter 26 in the current form;
restate in one cleanup pass afterwards. LTI: definitions take the system, George's matrix-level
proofs stay as private helpers, public parts project them at `s.A s.B …`. LTV: blocked on item 8
(`ContinuousLTV` is operator-valued and its theory assumes `A` continuous on `ℝ`; `DiscreteLTV`
is indexed by `ℕ`, George's DT LTV by `ℤ`) — do what is easy, record the rest.

## 13. Controllability (chapter 13, 2026-12-14)

**What:** `LinearSystems/Controllability/Gramian.lean` keeps George's continuous-time
controllability (`ControllableOn A B T` with square-integrable `Admissible` inputs and the
variation-of-constants `finalState`), the Gramians `gramian`, `gramianInf`, `ltvGramian`, the
reachability operator `reachOp` / `reachAdj` (plain functions, not a `ContinuousLinearMap` on
`Lp 2`), `ctrbMatrixN`, `ReachableIn` (ℕ-step DT reachability through `dtState`), and
`LTVControllableOn` (piecewise-continuous inputs, so not definitionally `ControllableOn` for
constant `A`), next to ControlLib's algebraic `IsControllable`, `controllabilityMatrix`,
`reachableSubspace`, `hautusControllabilityMatrix` (over ℂ only). `gramianInf` is the chapter 10
Lyapunov integral with `Aᵀ`, `BBᵀ`, not syntactically. `dtState` duplicates
`discForcedResponse` with constant matrices. Helpers duplicated from earlier chapters ride along
(`rank_eq_iff_surj`, `pow_eq_sum_range`, …; item 6).

**To fix:** with item 12, put `ControllableOn` / `gramian` on `ContinuousLTI` and make
`IsControllable` its algebraic characterization; add the real-to-complex rank transfer so the
real PBH tests come from `isControllable_iff_hautus`; express `reachOp` as a CLM on `Lp 2` and
`gramianInf` through the chapter 10 integral; unify `dtState` with `discForcedResponse` and
`LTVControllableOn`'s input class with `Admissible`.

## 14. Input–output stability (chapter 12, 2026-12-14)

**What:** `LinearSystems/IOStability.lean` keeps George's `matNormInf` (the maximum absolute row
sum, which is Mathlib's linfty operator norm `Matrix.linftyOpNormedAddCommGroup`, rectangular
matrices included) with its helpers (`norm_mulVec_le_matNormInf` = `Matrix.linfty_opNorm_mulVec`,
`matNormInf_mul_le` = `Matrix.linfty_opNorm_mul`, nonnegativity, triangle inequality,
continuity); George's `IsNorm` (private) next to `VectorNorm`; two BIBO notions with different
input classes (`IsBIBOStable`: `Admissible` inputs from `t = 0` through `forcedOutput`;
`IsUniformlyBIBOStable`: piecewise-continuous inputs from every `t₀ ≥ 0` through
`ltvZeroStateOutput`), bridged by `uniformlyBIBOStable_const_iff`; `IsISSWith` / `IsISS` next to
ControlLib's `ExponentiallyIncrementallyInputToStateStableWith` / `InputToStateStable`;
discrete-time BIBO in ℤ time (item 8); private copies, with proofs, of four bundles private in the
chapter 8–10 modules (`ltv_variation_of_constants`,
`isAsymptoticallyStable_linear_iff_expm_tendsto`, `lieDeriv_quadForm_linear`,
`isGloballyExponentiallyStable_linear_of_lyapunov_eq`).

**To fix:** replace `matNormInf` by Mathlib's norm under a local instance (a bridge
`matNormInf M = ‖M‖`) and delete the helpers; drop `IsNorm` for `VectorNorm` in the proofs;
unify the two BIBO input classes; derive `IsISSWith` from ControlLib's incremental notion once
item 8 gives Carathéodory solutions for piecewise-continuous coefficients; replace the four
private copies by the public parts of their chapters.

## 15. Kalman decomposition (chapter 15, from the coverage check, 2026-12-14)

**What:** ControlLib's `unobservableSubspace` (`Observability/Defs.lean`, `⨅ k, ker (C Aᵏ)`) and
hence `KalmanDecomposition/` are ℂ-only, while `reachableSubspace` works over any field. George's
chapter works over ℝ with an explicit real basis matrix, so the port keeps his `unobsSub`,
`kalZ`, `kalIdx`, `IsKalmanBasis`, `IsCtrbBasis`, `IsObsvBasis` and the index plumbing `idxSet`,
`blk`, `rowsOf`, `colsOf`, next to ControlLib's `KalmanDecomposition` (which allows any
complements but has no basis matrix, no sub-pair controllability/observability, no dimensions,
no input–output content). ControlLib's blocks are ordered `cuo, co, uuo, uo` = George's
`Z₂, Z₁, Z₄, Z₃`. George's `IsStabilizable`, `IsDetectable` (and DT versions) are new; ControlLib's
`plan.md` lists them as planned.

Ported 2026-12-14 (`KalmanDecomposition/Stabilizability.lean`, `ch15.md`), which adds:
`ControllableIn` as a definition (chapter 13 inlined it); `invariant_inf_sup` kept as a private
copy of Mathlib's `invtSubmodule.inf_mem` / `sup_mem`; private copies of
`lieDeriv_quadForm_linear` and `isGloballyExponentiallyStable_linear_of_lyapunov_eq` (third copies
after item 14); George's `rank_eq_iff_det_mul_transpose_ne_zero` and other matrix helpers public.

**To fix:** generalize `unobservableSubspace` (its invariance proof is Cayley–Hamilton, no ℂ
needed) and `KalmanDecomposition` to any field, add `unobservableSubspace = ker 𝒪`, then make
George's orthogonal `kalZ` one instance of ControlLib's decomposition and restate his results
with arbitrary complements; replace `unobsSub` by `unobservableSubspace`.

## 16. Realization and model reduction (chapter 16, from the coverage check, 2026-12-14)

**What:** George's twelve definitions (`IsRealization`, `markov`, `hankel`, `hankelShift`,
`hankelRank`, `IsMinimalRealization`, `IsHSV`, `IsBalanced`, `PastInput`, `pastReachOp`,
`pastReachAdj`, `obsInfAdj`) have no ControlLib counterpart and are kept. `IsHSV` describes the
same values as Mathlib's `LinearMap.singularValues` (with a choice of factors). The multiplicity
clauses could use ControlLib's `algMult` / `geoMult` on `complexify A`; `truncation_lyapunov`
could use ControlLib's `ContinuousLyapunovEquation`. `truncation_error_bound` and
`truncation_lower_bound` keep two hypotheses George's own comments mark as unneeded (`hgap`,
`hr0`), per the "George's statement as written" rule.

Ported 2026-12-15 (`Realization.lean`, `ch16.md`), which adds: sixteen private copies, with
George's proofs, of chapter 7, 14 and 15 bundles (`duality`, `kalman_form`, `io_map`,
`variation_of_constants`, … — listed in `ch16.md`); the helper `spectrum_complexify_conj_inv`
(the `P⁻¹AP` form of ControlLib's `spectrum_complexify_conj`).

**To fix:** replace the private copies by the public parts of their chapters; add the bridge to
`LinearMap.singularValues`; restate with `algMult`/`geoMult` and
`ContinuousLyapunovEquation`; drop the unneeded hypotheses; use the general lemma of item 18
("`Q ⪰ 0` plus observability gives Hurwitz") for `truncation_hurwitz`.

## 17. State feedback (chapter 17, from the coverage check, 2026-12-14)

**What:** George's `slidingGramian`, `weightedSlidingGramian`, `IsUniformlyControllable`,
`IsConjClosed` are kept. `slidingGramian` uses `Φ(t, τ)` where `ltvGramian` uses `Φ(t₁, τ)`;
`IsUniformlyControllable` names its constants and covers all real `t`, unlike chapter 11's
`IsUniformlyBoundedPosDef` (`t ≥ 0`). General facts left in the chapter file: the characteristic
polynomial of the companion matrix (`ccf_charpoly`; in neither Mathlib nor ControlLib), the
nilpotence helpers `isNilpotent_iff_charpoly_eq_X_pow`, `isNilpotent_iff_spectrum_zero`, and
"`(A, B)` controllable ⇒ `(−A, B)` controllable". Chapter 17's LTV bounds hold for every real
`t₀` while the chapter 11 notions start at `t₀ ≥ 0`.

Ported 2026-12-15 (`StateFeedback.lean`, `ch17.md`). `IsCTSolution` (Definition 5.1, George's
classical solution with feedback) is a fifth solution notion (item 1). The private copies of
earlier bundles listed in `ch16.md` recur here where chapter 17's proofs use them.

**To fix:** move `ccf_charpoly` next to `Matrix.companion` and the nilpotence lemmas to
`MatrixAlgebra/`; relate `slidingGramian` to `ltvGramian`; with item 12, a feedback constructor
on `ContinuousLTI` for the closed loop `⟨A + BK, B, C, D⟩`.

## 18. Observers and output feedback (chapter 18, from the coverage check, 2026-12-14)

**What:** George's `IsStateObserver`, `IsStabilizingObserverController`, `obsSlidingGramian`,
`weightedObsSlidingGramian` are kept (ControlLib's only observer is the nonlinear contraction
`observer_design`, weaker in the linear case). George's `obsg_isHurwitz_of_lyap` ("`AᵀP + PA ⪯
−CᵀC`, `P ≻ 0`, `(A, C)` observable ⇒ Hurwitz") is a general Lyapunov result that ControlLib's
`isHurwitz_of_continuousLyapunovEquation` (needs `Q ≻ 0`) does not cover; chapter 16 needs the
same fact. George's helpers `isHurwitz_iff_tendsto_expm_mulVec` and `tendsto_of_rec_iff_isSchur`
duplicate ControlLib's `isHurwitz_iff_tendsto_exp` / `isSchur_iff_tendsto_pow`. Chapter 18's LTV
section assumes `A`, `C` continuous on ℝ (ControlLib's own setting), unlike chapters 8–11.

**To fix:** state the semidefinite Lyapunov lemma once, next to ControlLib's Lyapunov-equation
theorems, and use it in chapters 16 and 18; derive the two helpers from ControlLib's theorems;
put the observer sliding Gramians next to chapter 17's; state "observable for every `T > 0`" as
ControlLib's `IsObservable` once the chapter 14 bridge exists; restate the LTV observer results
on ControlLib's `stateTransitionMatrix`.

**Port note (2026-12-15):** `Observers.lean` keeps George's private copies of the earlier
chapters' bundles, plus the observer duals `eq_zero_of_isNilpotent_sub_mul_of_le` and
`exists_isNilpotent_sub_mul_of_rank_eq` of chapter 17's deadbeat parts (same content after
transposing); `tendsto_of_rec_iff_isSchur` is tagged though it duplicates ControlLib's
`isSchur_iff_tendsto_pow`. `spectrum_blk_subset_spectrum_sub_mul_of_isObsvBasis` is more general
than ControlLib's `spectrum_blk_subset_spectrum_injection` (no `0 < k < n`); the latter could be
derived from it.

## 19. Observability (chapter 14, 2026-12-14)

**What:** `LinearSystems/Observability/Gramian.lean` keeps George's continuous-time observability
(`ObservableOn A C T`), the operator `obsOp` / `obsAdj` (plain functions, not a CLM on `Lp 2`),
the Gramians `obsGramian`, `obsGramianInf`, `ltvObsGramian`, `obsMatrixN`, `ObservableIn`,
`ReconstructibleIn` (ℕ-step DT through `dtState`), `LTVObservableOn`, `jordanFirstCols`, and the
observable canonical form `ocfA`, `ocfC` (`ocfC` is the `C` field of `ContinuousLTI.companion`;
`ocfA` is `(Matrix.companion α)ᵀ` up to George's layout), next to ControlLib's algebraic
`IsObservable`, `observabilityMatrix`, `unobservableSubspace` (ℂ only, item 15),
`hautusObservabilityMatrix`. `obsGramianInf` is the chapter 10 Lyapunov integral with
`Q = CᵀC`, not syntactically. Ten chapter 13 bundles are re-stated privately here (statements
only; the proofs assemble the public chapter 13 parts).

**To fix:** dual of item 13: with item 12, put `ObservableOn` / `obsGramian` on `ContinuousLTI`
and derive them from the chapter 13 notions by duality (`obsGramian_eq_gramian`) instead of
keeping a parallel copy; make `IsObservable` the algebraic characterization; express `ocfA`,
`ocfC` through `ContinuousLTI.companion`; drop the re-stated chapter 13 bundles once chapter 14's
proofs use the public parts directly.

## 20. Output regulation (chapter 19, 2026-12-15)

**What:** `LinearSystems/OutputRegulation.lean` keeps George's `SolvesOutputRegulation`,
`regMatrix` (`fromBlocks A B C 0`) and `exoClass`, and his helper closure public. Duplicates:
George's `expm_osc` is ControlLib's `expm_rotation`; `charpoly_toℂ_eq_map_ofRealHom`,
`forall_observableOn_iff_transpose`, `tendsto_pow_mulVec_of_isSchur` restate ControlLib facts under
George's names; `Realization.lean` (chapter 16) carries a `complexify_add` that duplicates
`MatrixAlgebra/Complexify.lean`. Theorem 19.3's existence and placement claims have no node:
they are chapter 17's `isStabilizable_iff_exists_isHurwitz_add_mul` /
`controllableOn_iff_forall_isConjClosed_exists_charpoly_eq_prod` applied to the augmented pair
plus the new augmented-pair parts. The disturbance-observer update form is chapter 18's
`predictionObserver_update_eq` applied to the augmented system.

**To fix:** derive George's duplicate helpers from ControlLib's and drop them; delete
`Realization.lean`'s `complexify_add`; optionally add the two Theorem 19.3 corollaries as nodes.

## 21. Finite-horizon LQR (chapter 20, 2026-12-15)

**What:** `LinearSystems/FiniteHorizonLQR.lean` keeps George's `riccatiStep`, `riccatiSeq`,
`lqrCost`, `lqrValue`, `lqrGain`, all on time-indexed data, with matrix lemmas such as
`lqr_dot_swap` (Mathlib's `dotProduct_transpose_mulVec`) in the public helper closure. The value
function is a real `sInf` over trajectories (not on ControlLib's `DiscreteSystem`), and the cost
is a plain sum (no `DiscreteSystem.trajectoryFrom`). ControlLib's DARE example
(`Examples/Thompson.lean`) is not related to `riccatiStep`. Definition 20.3 is a node on a
theorem (`lqrCost_tracking_eq`).

**To fix:** restate the trajectories through `DiscreteSystem.trajectoryFrom`; derive George's
duplicate matrix helpers from Mathlib; connect the Thompson example to `riccatiStep`.

## 22. Infinite-horizon LQR (chapter 21, 2026-12-15)

**What:** `LinearSystems/InfiniteHorizonLQR.lean` keeps George's `ihlqrCost` (an `ℝ≥0∞`-valued
supremum), `ihlqrValue`, `IsDARESolution`, `IsStabilizingDARESolution`, `IsRecedingHorizonLaw`,
and his own `IsExponentiallyStableDT` (ControlLib has
`DiscreteLTI.locallyExponentiallyStable_iff_isSchur`). George's Stein-equation helpers
(existence for semidefinite forcing, `exists_stein_solution`) cover what ControlLib's
`DiscreteLyapunovEquation` theorems (positive-definite forcing) do not; chapters 23, 25, 26 need
the same semidefinite version. Copies of ControlLib-private chapter 17 bundles (`deadbeat`,
`dt_placement`) are private here.

**To fix:** state Stein existence/uniqueness once for positive-semidefinite forcing next to
ControlLib's discrete Lyapunov theorems; replace `IsExponentiallyStableDT` by ControlLib's notion;
write the trajectories with `DiscreteSystem.trajectoryFrom`.

## 23. Continuous-time LQR (chapter 22, 2026-12-15)

**What:** `LinearSystems/ContinuousTimeLQR.lean` keeps George's `lqrValueCT`, `ihlqrCostCT`,
`ihlqrValueCT`, `IsRiccatiDESolution`, `IsCARESolution`, `ricF`, `zeroInputCost`; its trajectories
use George's `IsCTSolutionOn` (piecewise-continuous inputs, item 1), not ControlLib's
`ContinuousLTI`. The `P_K` equation is written inline rather than as ControlLib's
`ContinuousLyapunovEquation`; ControlLib has no real "Hurwitz ⇒ unique Lyapunov solution" theorem,
so `kleinman_care_existsUnique_lyapunov` carries it. George's `eq_zero_of_integral_eq_zero` is
already in `Controllability/Gramian.lean`. Chapter 17 and chapter 22 both have a Kleinman
iteration result (state feedback vs. CARE).

**To fix:** state the `P_K` equations through `ContinuousLyapunovEquation`; add the real Hurwitz ⇒
unique Lyapunov solution theorem and derive the Kleinman part from it; drop the duplicate
integral lemma; relate the two Kleinman results.

## 24. Random vectors and stochastic LQ control (chapter 23, 2026-12-15)

**What:** `LinearSystems/StochasticLQ.lean` keeps George's probability definitions
(`HasFiniteSecondMoments`, `meanVec`, `covMat`, `secondMomentMat`, `crossCovMat`) rather than
Mathlib's `MemLp x 2`, `covariance`/`variance`; `stochTraj` duplicates ControlLib's
`DiscreteSystem.trajectoryFrom` (pathwise, per ω). The Stein results (`steady`) are stated with
positive-semidefinite forcing, more general than ControlLib's
`IsSchur.exists_posDef_unique_solution_discrete_lyapunov` (positive-definite forcing); chapters 25
and 26 re-prove the same Stein facts in George's library. `transpose_covMat` /
`transpose_secondMomentMat` are kept beside the PSD theorems because they need no integrability.

**To fix:** define the moments through Mathlib (`MemLp`, `covariance`), `stochTraj` through
`trajectoryFrom`; generalise ControlLib's Stein lemma to PSD forcing and derive `steady`, chapter
25's `uncorrelated`/`moments`/`ssfilter` and chapter 26's Stein parts from it.

## 25. Linear estimation (chapter 24, 2026-12-15)

**What:** `LinearSystems/LinearEstimation.lean` keeps George's Gaussian predicates
(`IsGaussianVec` with a density, `IsGaussianVecPSD` through a factorization) beside Mathlib's
`multivariateGaussian`, `IsGaussian` and `HasGaussianLaw`; `mse` and `IsMMSEEstimator` are
George's. Chapter 25's `conditioning` (possibly degenerate joint law) is strictly more general than
chapter 24's `conditioning`/`gaussmmse` (joint covariance positive definite).

**To fix:** settle on one Gaussian notion (Mathlib's `HasGaussianLaw` with explicit mean and
covariance), restate the chapter 24–26 results through it, and derive chapter 24's conditioning
results from chapter 25's.

## 26. The Kalman filter (chapter 25, 2026-12-15)

**What:** `LinearSystems/KalmanFilter.lean` keeps George's filter definitions. `kfRic A C W V`
equals chapter 20's `riccatiStep Aᵀ Cᵀ W V` (up to `add_comm`), and the `steady` parts restate
chapter 21's DARE results at `(Aᵀ, Cᵀ, W, V)` with their own proofs; `IsFilterARESolution` equals
`S ⪰ 0 ∧ IsDARESolution Aᵀ Cᵀ W V S` only when `V ≻ 0`. `observerPred` duplicates the chapter 18
prediction observer (a recursion hypothesis there). George's `IsAffineIn` machinery carries the
pointwise Gaussian predicate (item 25). ControlLib lacks the discrete-time bridge
`IsDetectableDT A C ↔ IsStabilizableDT Aᵀ Cᵀ`.

**To fix:** make `kfRic` an abbreviation of `riccatiStep Aᵀ Cᵀ W V`; add the discrete-time
duality bridge and derive the `steady` parts from chapter 21; state `observerPred` through the
chapter 18 observer.

## 27. LQG control (chapter 26, 2026-12-15)

**What:** `LinearSystems/LQG.lean` keeps George's `kfPredCov`/`kfFiltCov`, which duplicate the
covariance components of chapter 25's `kfPred`/`kfFilt`; George's `stein_unique`,
`stein_iter_tendsto` and `covMat_rec_tendsto` re-prove chapter 23's Stein facts (item 24). The
closed-loop Schur statement goes through `reindex finSumFinEquiv`, unnecessary with ControlLib's
`IsSchur` on any `Fintype`. As in chapters 23–25, several declarations private in one module are
re-copied (private) into the next because private names are not importable.

**To fix:** define `kfPredCov`/`kfFiltCov` as the components of `kfPred`/`kfFilt`; derive the
Stein parts from one PSD-forcing Stein lemma; state the closed loop on `Fin n ⊕ Fin n`; make the
re-copied private helpers public once, in the module that owns them.

## 7. Related notes recorded in the chapter files

- Chapter 4 (`ch04.md`): the Schur and norm duplicates (items 2 and 5).
- Chapter 5 (`ch05.md`): continuous- vs discrete-time asymmetry (`ContinuousLTV` operator-valued,
  `DiscreteLTV` matrix-valued); `HasJacobianAt` square-only.
- Chapter 6 (`ch06.md`): `matFun` (item 3); statements use
  George's Jordan block layout `finSigmaFinEquiv.trans (finCongr h)`; some parts keep unused
  hypotheses of George's bundles.
- Chapter 7: George's 2×2 real Jordan block `[α -β; β α]` (`M⁻¹AM`) vs ControlLib's
  `realJordanBlock` `[a b; -b a]` (`T A T⁻¹`).
- Chapter 10 (`ch10.md`): the Ostrowski–Schneider inertia theorem was pruned with its example
  (`l10:ex:detect`); it is in neither ControlLib nor Mathlib.
