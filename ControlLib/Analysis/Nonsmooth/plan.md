# Plan: Nonsmooth analysis

Calculus for locally Lipschitz functions `f : E → ℝ` on a real inner product space, following
Clarke.  It supports Lyapunov theory for differential inclusions
(`Stability/Inclusion/`) and does not mention differential inclusions itself.

## Status

| Result | Lean name | File | Status |
|---|---|---|---|
| Generalized directional derivative `f°(x; v)` | `clarkeDirDeriv` | `ClarkeGradient.lean` | ✅ done |
| Bound `\|f°(x; v)\| ≤ K ‖v‖` | `abs_clarkeDirDeriv_le` | `ClarkeGradient.lean` | ✅ done |
| Lower bounds along sequences | `le_clarkeDirDeriv_of_tendsto` | `ClarkeGradient.lean` | ✅ done |
| Strictly differentiable: `f°(x; v) = f'(v)` | `clarkeDirDeriv_eq_of_hasStrictFDerivAt` | `ClarkeGradient.lean` | ✅ done |
| Generalized gradient `∂f(x)` | `clarkeGradient` | `ClarkeGradient.lean` | ✅ done |
| `∂f(x)` convex, closed, bounded by `K`, compact | `convex_clarkeGradient`, `isClosed_clarkeGradient`, `clarkeGradient_subset_closedBall`, `isCompact_clarkeGradient` | `ClarkeGradient.lean` | ✅ done |
| Strictly differentiable: `∂f(x) = {∇f(x)}` | `clarkeGradient_eq_singleton_of_hasStrictFDerivAt` | `ClarkeGradient.lean` | ✅ done |
| Critical points; local extrema are critical | `IsClarkeCritical`, `IsLocalMin.isClarkeCritical`, `IsLocalMax.isClarkeCritical` | `ClarkeGradient.lean` | ✅ done |
| Regular functions | `IsClarkeRegularAt` | `Regular.lean` | ✅ done |
| Strictly differentiable ⇒ regular | `isClarkeRegularAt_of_hasStrictFDerivAt` | `Regular.lean` | ✅ done |
| Derivative of a regular function along a curve | `IsClarkeRegularAt.eq_clarkeDirDeriv_of_hasDerivAt`, `.inner_eq_of_hasDerivAt` | `Regular.lean` | ✅ done |
| Set-valued Lie derivative | `setValuedLieDerivative` | `SetValuedLieDerivative.lean` | ✅ done |
| Smooth case of the set-valued Lie derivative | `setValuedLieDerivative_eq_image_of_hasStrictFDerivAt` | `SetValuedLieDerivative.lean` | ✅ done |
| `f°` subadditive and positively homogeneous in `v` | `clarkeDirDeriv_add_le`, `clarkeDirDeriv_smul` | `ClarkeGradient.lean` | ✅ done |
| `(-f)°(x; v) = f°(x; -v)` | `clarkeDirDeriv_neg` | `ClarkeGradient.lean` | ✅ done |
| `∂f(x)` nonempty in finite dimensions | `nonempty_clarkeGradient` | `ClarkeGradient.lean` | ✅ done (Hahn–Banach for the sublinear `f°(x; ·)`) |
| Support function `f°(x; v) = max_{ζ ∈ ∂f(x)} ⟨ζ, v⟩` | `exists_mem_clarkeGradient_inner_eq` | `ClarkeGradient.lean` | ✅ done |
| Upper semicontinuity of `f°(·; v)` and of `∂f`; `∂f` locally bounded; critical set closed | `eventually_clarkeDirDeriv_le`, `upperHemicontinuousAt_clarkeGradient`, `isLocallyBounded_clarkeGradient`, `isClosed_setOf_isClarkeCritical` | `ClarkeGradient.lean` | ✅ done |
| Joint upper semicontinuity of `f°` in `(x, v)` | | `ClarkeGradient.lean` | open |
| Subtracting a constant changes neither `f°`, `∂f`, regularity nor `L̃_F f` | `clarkeDirDeriv_sub_const`, `clarkeGradient_sub_const`, `IsClarkeRegularAt.sub_const`, `setValuedLieDerivative_sub_const` | all three files | ✅ done |
| Calculus rules: `∂(-f)`, dilation (38), sum (39), finite maxima and minima (Proposition 7), with equality for regular functions | `clarkeGradient_neg`, `clarkeGradient_const_mul`, `clarkeGradient_add_subset`, `clarkeGradient_iSup_subset`, `clarkeGradient_iInf_subset`, `IsClarkeRegularAt.clarkeGradient_add`, `clarkeGradient_iSup_eq`, `clarkeGradient_iInf_eq` | `ClarkeGradient.lean`, `Regular.lean` | ✅ done (Proposition 7 with the closed convex hull) |
| Convex ⇒ regular; `f°(x; v) ≤ (f(x + l v) - f(x)) / l` | `ConvexOn.isClarkeRegularAt`, `ConvexOn.clarkeDirDeriv_le` | `Regular.lean` | ✅ done |
| Least-norm element and the descent direction `-Ln(∂f(x))` (47) | `leastNorm`, `exists_leastNorm_eq_singleton`, `exists_forall_mem_Ioo_le_of_mem_leastNorm` | `Analysis/SetValued.lean`, `ClarkeGradient.lean` | ✅ done |
| Gradient-limit formula `∂f(x) = co{lim ∇f(xᵢ)}` (37) | `mem_clarkeGradient_of_tendsto_gradient` | `ClarkeGradient.lean` | inclusion `⊇` done; equality open, needs Rademacher's theorem |
| Proximal subdifferential, membership, convexity, local minimizers | `proximalSubdifferential`, `mem_proximalSubdifferential_iff`, `convex_proximalSubdifferential`, `IsLocalMin.zero_mem_proximalSubdifferential` | `Proximal.lean` | ✅ done |
| Dilation and sum rules; `C²` functions; proximal ⊆ Clarke | `proximalSubdifferential_const_mul`, `add_subset_proximalSubdifferential_add`, `proximalSubdifferential_add_eq_of_contDiffAt`, `proximalSubdifferential_eq_singleton_of_contDiffAt`, `proximalSubdifferential_subset_clarkeGradient` | `Proximal.lean` | ✅ done |
| Convex functions: subgradient inequality, `∂_P f = ∂f`, nonempty, compact, usc, locally bounded, differentiable case, critical points are minimizers | `ConvexOn.mem_proximalSubdifferential_iff`, `ConvexOn.clarkeGradient_eq_proximalSubdifferential`, … | `Proximal.lean` | ✅ done |
| Fuzzy sum rule (58), chain rule (59), density theorem | | `Proximal.lean` | open |

## Conventions

* `∂f(x)` is defined from `f°` rather than from limits of nearby gradients.  The two agree for
  locally Lipschitz functions on finite-dimensional spaces, but the gradient-limit formula needs
  Rademacher's theorem.
* `clarkeDirDeriv` is a real `limsup`.  Every result assumes `f` Lipschitz on a neighborhood of
  the point, which makes the difference quotients bounded there.
