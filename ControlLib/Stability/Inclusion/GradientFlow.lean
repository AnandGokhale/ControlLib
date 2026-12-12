/-
Copyright (c) 2026 Francesco Bullo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Francesco Bullo
-/
module

public import ControlLib.Stability.Inclusion.LyapunovTheorems
public import Architect

/-!
# `Stability.Inclusion.GradientFlow` — stability of nonsmooth gradient flows

The nonsmooth gradient flow `ẋ ∈ -∂f(x)` of a locally Lipschitz regular function `f` decreases
`f`: every element of the set-valued Lie derivative of `f` along the flow is `-‖ζ‖²` for some
`ζ ∈ ∂f(x)`.  Hence strict local minimizers of `f` are strongly stable, and solutions with bounded
initial sublevel set approach the critical points of `f`.

## Main results

* `setValuedLieDerivative_clarkeGradientFlow_nonpos`: the set-valued Lie derivative of `f` along
  its gradient flow is nonpositive.
* `isClarkeCritical_of_zero_mem_setValuedLieDerivative_clarkeGradientFlow`: it contains `0` only
  at critical points.
* `stronglyStable_clarkeGradientFlow`: strict local minimizers are strongly stable.
* `tendsto_infDist_setOf_isClarkeCritical`: solutions approach the critical set.

## Implementation notes

The convergence result assumes that the sublevel set `{y | f y ≤ f (x 0)}` is bounded.  The
paper asks for bounded level sets, which is not enough: `y ↦ -y²` on `ℝ` is smooth with bounded
level sets, and the solution of its gradient flow from `1` is `exp (2 t)`, which approaches no
critical point.
-/

@[expose] public section

open Set Filter Topology Metric
open scoped NNReal Pointwise

namespace DifferentialInclusion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E → ℝ} {y : E}

/-- **The gradient flow decreases `f`.**  Every element of the set-valued Lie derivative of `f`
along its nonsmooth gradient flow is nonpositive.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
equation (67). -/
@[blueprint "lem:setValuedLieDerivative-clarkeGradientFlow-nonpos"
  (title := "The gradient flow decreases the function")
  (latexEnv := "lemma")
  (statement := /-- Every element of the set-valued Lie derivative
    (\cref{def:setValuedLieDerivative}) of $f$ along its nonsmooth gradient flow
    (\cref{def:differentialInclusion-clarkeGradientFlow}) is nonpositive.

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), equation (67). -/)
  (proof := /-- An element $a$ comes with $v \in -\partial f(y)$ such that
    $\langle \zeta, v \rangle = a$ for all $\zeta \in \partial f(y)$.  Taking $\zeta = -v$ gives
    $a = -\|v\|^2 \le 0$. -/)]
lemma setValuedLieDerivative_clarkeGradientFlow_nonpos {c : ℝ}
    (hc : c ∈ setValuedLieDerivative (clarkeGradientFlow f).F f y) : c ≤ 0 := by
  obtain ⟨v, hv, hζ⟩ := hc
  have h := hζ (-v) (Set.mem_neg.1 hv)
  rw [inner_neg_left, real_inner_self_eq_norm_sq] at h
  nlinarith [sq_nonneg ‖v‖]

/-- **The Lie derivative of the gradient flow vanishes only at critical points.**  If `0` belongs
to the set-valued Lie derivative of `f` along its nonsmooth gradient flow at `y`, then `y` is a
critical point of `f`.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
equation (68). -/
@[blueprint "lem:isClarkeCritical-of-zero-mem-setValuedLieDerivative-clarkeGradientFlow"
  (title := "Zeros of the Lie derivative of the gradient flow")
  (latexEnv := "lemma")
  (statement := /-- If $0$ belongs to the set-valued Lie derivative
    (\cref{def:setValuedLieDerivative}) of $f$ along its nonsmooth gradient flow
    (\cref{def:differentialInclusion-clarkeGradientFlow}) at $y$, then $y$ is a critical point of
    $f$ (\cref{def:isClarkeCritical}).

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), equation (68). -/)
  (proof := /-- There is $v \in -\partial f(y)$ with $\langle \zeta, v \rangle = 0$ for all
    $\zeta \in \partial f(y)$.  Taking $\zeta = -v$ gives $\|v\|^2 = 0$, so
    $0 = -v \in \partial f(y)$. -/)]
lemma isClarkeCritical_of_zero_mem_setValuedLieDerivative_clarkeGradientFlow
    (h0 : 0 ∈ setValuedLieDerivative (clarkeGradientFlow f).F f y) : IsClarkeCritical f y := by
  obtain ⟨v, hv, hζ⟩ := h0
  have hv' : -v ∈ clarkeGradient f y := Set.mem_neg.1 hv
  have h := hζ (-v) hv'
  rw [inner_neg_left, real_inner_self_eq_norm_sq, neg_eq_zero, sq_eq_zero_iff,
    norm_eq_zero] at h
  rw [h, neg_zero] at hv'
  exact hv'

variable [CompleteSpace E]

/-- **Strict minimizers are strongly stable for the gradient flow.**  If `f` is locally Lipschitz
and regular on an open set `D` containing a strict local minimizer `x_eq` of `f`, then `x_eq` is
strongly stable for the nonsmooth gradient flow of `f`.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
Proposition 11. -/
@[blueprint "thm:differentialInclusion-stronglyStable-clarkeGradientFlow"
  (title := "Strict minimizers are stable for the gradient flow")
  (statement := /-- Let $E$ be a finite-dimensional real inner product space, $D \subseteq E$
    open, and $f$ locally Lipschitz on $D$ and regular at every point of $D$
    (\cref{def:isClarkeRegularAt}).  If $x_{\mathrm{eq}} \in D$ and $f(x_{\mathrm{eq}}) < f(y)$
    for every $y \ne x_{\mathrm{eq}}$ near $x_{\mathrm{eq}}$, then $x_{\mathrm{eq}}$ is strongly
    stable (\cref{def:differentialInclusion-stronglyStable}) for the nonsmooth gradient flow of
    $f$ (\cref{def:differentialInclusion-clarkeGradientFlow}).

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), Proposition 11. -/)
  (proof := /-- On an open neighborhood of $x_{\mathrm{eq}}$ inside $D$ where $x_{\mathrm{eq}}$ is
    the strict minimizer, $y \mapsto f(y) - f(x_{\mathrm{eq}})$ is a nonsmooth Lyapunov function
    (\cref{def:differentialInclusion-isNonsmoothLyapunovFunctionOn}).  Subtracting a constant
    changes neither regularity nor the set-valued Lie derivative
    (\cref{lem:isClarkeRegularAt-sub-const}, \cref{lem:setValuedLieDerivative-sub-const}), which
    is nonpositive (\cref{lem:setValuedLieDerivative-clarkeGradientFlow-nonpos}).  Apply
    \cref{thm:differentialInclusion-isNonsmoothLyapunovFunctionOn-stronglyStable}. -/)]
theorem stronglyStable_clarkeGradientFlow [FiniteDimensional ℝ E] {D : Set E} {x_eq : E}
    (hD : IsOpen D) (hxD : x_eq ∈ D) (hf : LocallyLipschitzOn D f)
    (hreg : ∀ y ∈ D, IsClarkeRegularAt f y) (hmin : ∀ᶠ y in 𝓝 x_eq, y ≠ x_eq → f x_eq < f y) :
    (clarkeGradientFlow f).StronglyStable x_eq := by
  obtain ⟨t, ht, htO, hxt⟩ := _root_.eventually_nhds_iff.1 hmin
  refine IsNonsmoothLyapunovFunctionOn.stronglyStable (f := fun y => f y - f x_eq)
    (D := D ∩ t) ⟨hD.inter htO, ⟨hxD, hxt⟩, fun y hy => ?_, fun y hy => (hreg y hy.1).sub_const _,
      sub_self _, fun y hy hne => sub_pos.2 (ht y hy.2 hne), fun y _ c hc => ?_⟩
  · obtain ⟨K, s, hs, hfs⟩ := hf.mono inter_subset_left hy
    exact ⟨K, s, hs, LipschitzOnWith.of_dist_le_mul fun a ha b hb => by
      rw [dist_sub_right]
      exact hfs.dist_le_mul a ha b hb⟩
  · rw [setValuedLieDerivative_sub_const] at hc
    exact setValuedLieDerivative_clarkeGradientFlow_nonpos hc

/-- **Solutions of the gradient flow approach the critical set.**  If `f` is locally Lipschitz and
regular, every solution of its nonsmooth gradient flow on `[0, ∞)` whose initial sublevel set is
bounded approaches the set of critical points of `f`.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
Proposition 11. -/
@[blueprint "thm:differentialInclusion-tendsto-infDist-setOf-isClarkeCritical"
  (title := "Gradient flows approach the critical set")
  (statement := /-- Let $E$ be a finite-dimensional real inner product space and $f$ locally
    Lipschitz and regular at every point (\cref{def:isClarkeRegularAt}).  If $x$ is a solution
    of the nonsmooth gradient flow of $f$ (\cref{def:differentialInclusion-clarkeGradientFlow})
    on $[0, \infty)$ and $\{y : f(y) \le f(x(0))\}$ is bounded, then the distance from $x(t)$ to
    the set of critical points of $f$ (\cref{def:isClarkeCritical}) tends to $0$.

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), Proposition 11. -/)
  (proof := /-- $f \circ x$ is nonincreasing
    (\cref{lem:differentialInclusion-isSolutionOn-antitoneOn-comp},
    \cref{lem:setValuedLieDerivative-clarkeGradientFlow-nonpos}), so $x$ stays in the compact
    sublevel set $K$.  There $-\partial f$ is upper semicontinuous with closed convex bounded
    values (\cref{thm:upperHemicontinuousAt-clarkeGradient},
    \cref{lem:isLocallyBounded-clarkeGradient}), so the $\omega$-limit set of $x$ lies in the
    closure of $K \cap \{y : 0 \in \widetilde{\mathcal{L}}_F f(y)\}$
    (\cref{lem:differentialInclusion-isSolutionOn-omegaLimitSet-subset-closure}).  That set
    consists of critical points
    (\cref{lem:isClarkeCritical-of-zero-mem-setValuedLieDerivative-clarkeGradientFlow}) and the
    critical set is closed (\cref{lem:isClosed-setOf-isClarkeCritical}).  Finally $x$ approaches
    its nonempty $\omega$-limit set (\cref{ctds:ex:omegalimit-weakly-contracting:iii}). -/)]
theorem tendsto_infDist_setOf_isClarkeCritical [FiniteDimensional ℝ E] {x : ℝ → E}
    (hf : LocallyLipschitz f) (hreg : ∀ y, IsClarkeRegularAt f y)
    (hx : (clarkeGradientFlow f).IsSolutionOn x (Ici 0))
    (hbdd : Bornology.IsBounded {y | f y ≤ f (x 0)}) :
    Tendsto (fun t => infDist (x t) {y | IsClarkeCritical f y}) atTop (𝓝 0) := by
  set K := {y | f y ≤ f (x 0)} with hK_def
  have hK : IsCompact K :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_le hf.continuous continuous_const) hbdd
  have hfU : LocallyLipschitzOn univ f := locallyLipschitzOn_univ.2 hf
  have hle : ∀ y, ∀ c ∈ setValuedLieDerivative (clarkeGradientFlow f).F f y, c ≤ 0 :=
    fun _ _ hc => setValuedLieDerivative_clarkeGradientFlow_nonpos hc
  have hxK : ∀ t, 0 ≤ t → x t ∈ K := fun t ht =>
    (hx.mono (Icc_subset_Ici_self : Icc (0 : ℝ) t ⊆ Ici 0)).antitoneOn_comp isOpen_univ hfU
      (fun y _ => hreg y) (mapsTo_univ _ _) (fun s _ => hle _) ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  obtain ⟨C, hC⟩ :=
    ((isLocallyBounded_clarkeGradient hf).isBounded_biUnion_of_isCompact hK).exists_norm_le
  have hM : ∀ y ∈ K, ∀ w ∈ (clarkeGradientFlow f).F y, ‖w‖ ≤ (Real.toNNReal C : ℝ) :=
    fun y hy w hw => by
      rw [← norm_neg]
      exact (hC (-w) (mem_iUnion₂.2 ⟨y, hy, Set.mem_neg.1 hw⟩)).trans (Real.le_coe_toNNReal C)
  have husc : ∀ y ∈ K, UpperHemicontinuousAt (clarkeGradientFlow f).F y := fun y _ => by
    obtain ⟨L, s, hs, hfs⟩ := hf y
    exact (upperHemicontinuousAt_clarkeGradient hs hfs).neg
  have hω := hx.omegaLimitSet_subset_closure hK hxK hM husc
    (fun _ _ => convex_clarkeGradient.neg) (fun _ _ => isClosed_clarkeGradient.neg) isOpen_univ
    (subset_univ K) hfU (fun y _ => hreg y) (fun y _ => hle y)
  have hcrit : omegaLimitSet x ⊆ {y | IsClarkeCritical f y} :=
    hω.trans (closure_minimal
      (fun y hy => isClarkeCritical_of_zero_mem_setValuedLieDerivative_clarkeGradientFlow hy.2)
      (isClosed_setOf_isClarkeCritical hf))
  have hbddx : Bornology.IsBounded (x '' Ici 0) :=
    hK.isBounded.subset (image_subset_iff.2 fun t ht => hxK t ht)
  exact squeeze_zero (fun _ => infDist_nonneg)
    (fun _ => infDist_le_infDist_of_subset hcrit (nonempty_omegaLimitSet_of_isBounded hbddx))
    (tendsto_infDist_omegaLimitSet_of_isBounded hbddx)

end DifferentialInclusion
