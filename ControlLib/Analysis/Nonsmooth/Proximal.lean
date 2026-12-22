/-
Copyright (c) 2026 Francesco Bullo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Francesco Bullo
-/
module

public import ControlLib.Analysis.Nonsmooth.Regular
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Architect

/-!
# The proximal subdifferential

A vector `ζ` is a **proximal subgradient** of `f : H → ℝ` at `x` when, for some `σ` and all `y`
near `x`,
  `f y ≥ f x + ⟪ζ, y - x⟫ - σ * ‖y - x‖ ^ 2`,
that is, when a downward parabola with slope `ζ` at `x` fits under the graph of `f` near `x`.  The
set of proximal subgradients is the proximal subdifferential `proximalSubdifferential f x`.  It is
convex but may be empty, and it does not need `f` to be locally Lipschitz.

## Main results

* `IsLocalMin.zero_mem_proximalSubdifferential`: at a local minimizer, `0` is a proximal
  subgradient.
* `proximalSubdifferential_const_mul`, `add_subset_proximalSubdifferential_add`,
  `proximalSubdifferential_add_eq_of_contDiffAt`: scaling and sum rules.
* `proximalSubdifferential_eq_singleton_of_contDiffAt`: for a function twice continuously
  differentiable at `x`, the proximal subdifferential is the gradient.
* `proximalSubdifferential_subset_clarkeGradient`: for a function Lipschitz near `x`, proximal
  subgradients are generalized gradients.
* `ConvexOn.mem_proximalSubdifferential_iff`: for a convex function, the proximal subgradients are
  the subgradients of convex analysis, `f y ≥ f x + ⟪ζ, y - x⟫` for all `y`.
* `ConvexOn.clarkeGradient_eq_proximalSubdifferential`: for a convex function on a
  finite-dimensional space, the proximal subdifferential equals the generalized gradient, and so is
  nonempty, compact, upper semicontinuous and locally bounded.
* `ConvexOn.proximalSubdifferential_eq_singleton_of_hasGradientAt`: for a convex function
  differentiable at `x`, the proximal subdifferential is the gradient.
-/

@[expose] public section

open Set Filter Topology Metric
open scoped NNReal Pointwise

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f g : H → ℝ} {x ζ : H}

section Basic

/-- The **proximal subdifferential** of `f` at `x`: the vectors `ζ` such that, for some `σ` and all
`y` near `x`, `f x + ⟪ζ, y - x⟫ - σ * ‖y - x‖ ^ 2 ≤ f y`.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
equation (51). -/
@[blueprint "def:proximalSubdifferential"
  (title := "Proximal subdifferential")
  (statement := /-- Let $H$ be a real inner product space and $f : H \to \mathbb{R}$.  A vector
    $\zeta$ is a \emph{proximal subgradient} of $f$ at $x$ if there is $\sigma \in \mathbb{R}$
    such that
    \[ f(y) \ge f(x) + \langle \zeta, y - x \rangle - \sigma \|y - x\|^2 \]
    for all $y$ near $x$.  The \emph{proximal subdifferential} $\partial_P f(x)$ is the set of
    proximal subgradients of $f$ at $x$.

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), equation (51). -/)]
def proximalSubdifferential (f : H → ℝ) (x : H) : Set H :=
  {ζ | ∃ σ : ℝ, ∀ᶠ y in 𝓝 x, f x + inner ℝ ζ (y - x) - σ * ‖y - x‖ ^ 2 ≤ f y}

/-- Membership in the proximal subdifferential, with an explicit radius. -/
@[blueprint "lem:mem-proximalSubdifferential-iff"
  (title := "Membership in the proximal subdifferential")
  (latexEnv := "lemma")
  (statement := /-- $\zeta \in \partial_P f(x)$ (\cref{def:proximalSubdifferential}) if and only if
    there are $\sigma \in \mathbb{R}$ and $\delta > 0$ with
    $f(x) + \langle \zeta, y - x \rangle - \sigma \|y - x\|^2 \le f(y)$ for all
    $y \in B(x, \delta)$. -/)
  (proof := /-- Neighborhoods of $x$ contain balls. -/)]
lemma mem_proximalSubdifferential_iff : ζ ∈ proximalSubdifferential f x ↔
    ∃ σ : ℝ, ∃ δ > 0, ∀ y ∈ ball x δ, f x + inner ℝ ζ (y - x) - σ * ‖y - x‖ ^ 2 ≤ f y := by
  simp only [proximalSubdifferential, mem_ofPred_eq, Metric.eventually_nhds_iff, mem_ball]

/-- **The proximal subdifferential is convex.**

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
proximal subdifferential. -/
@[blueprint "lem:convex-proximalSubdifferential"
  (title := "The proximal subdifferential is convex")
  (latexEnv := "lemma")
  (statement := /-- $\partial_P f(x)$ (\cref{def:proximalSubdifferential}) is convex.

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), proximal subdifferential. -/)
  (proof := /-- If $\zeta_1$ and $\zeta_2$ satisfy the inequality with $\sigma_1$ and
    $\sigma_2$, then $a \zeta_1 + b \zeta_2$ satisfies it with $a \sigma_1 + b \sigma_2$. -/)]
lemma convex_proximalSubdifferential : Convex ℝ (proximalSubdifferential f x) := by
  rintro ζ₁ ⟨σ₁, h₁⟩ ζ₂ ⟨σ₂, h₂⟩ a b ha hb hab
  refine ⟨a * σ₁ + b * σ₂, ?_⟩
  filter_upwards [h₁, h₂] with y hy₁ hy₂
  have e : f x + inner ℝ (a • ζ₁ + b • ζ₂) (y - x) - (a * σ₁ + b * σ₂) * ‖y - x‖ ^ 2 =
      a * (f x + inner ℝ ζ₁ (y - x) - σ₁ * ‖y - x‖ ^ 2) +
        b * (f x + inner ℝ ζ₂ (y - x) - σ₂ * ‖y - x‖ ^ 2) := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    linear_combination (f x) * hab.symm
  rw [e]
  calc _ ≤ a * f y + b * f y :=
        add_le_add (mul_le_mul_of_nonneg_left hy₁ ha) (mul_le_mul_of_nonneg_left hy₂ hb)
    _ = f y := by rw [← add_mul, hab, one_mul]

/-- **Local minimizers are proximal critical points**: at a local minimizer `x` of `f`, `0` is a
proximal subgradient.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
critical points. -/
@[blueprint "lem:isLocalMin-zero-mem-proximalSubdifferential"
  (title := "Local minimizers are critical")
  (latexEnv := "lemma")
  (statement := /-- If $x$ is a local minimizer of $f$, then $0 \in \partial_P f(x)$
    (\cref{def:proximalSubdifferential}).

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), critical points. -/)
  (proof := /-- Take $\sigma = 0$. -/)]
lemma IsLocalMin.zero_mem_proximalSubdifferential (h : IsLocalMin f x) :
    0 ∈ proximalSubdifferential f x :=
  ⟨0, h.mono fun y hy => by simpa using hy⟩

/-- **Dilation rule**: `∂_P (s f)(x) = s ∂_P f(x)` for `s > 0`.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
equation (56). -/
@[blueprint "lem:proximalSubdifferential-const-mul"
  (title := "Dilation rule")
  (latexEnv := "lemma")
  (statement := /-- If $s > 0$, then $\partial_P(s f)(x) = s\, \partial_P f(x)$
    (\cref{def:proximalSubdifferential}).

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), equation (56). -/)
  (proof := /-- Divide or multiply the defining inequality by $s$, with $\sigma$ scaled
    accordingly. -/)]
lemma proximalSubdifferential_const_mul {s : ℝ} (hs : 0 < s) :
    proximalSubdifferential (fun y => s * f y) x = s • proximalSubdifferential f x := by
  ext ζ
  rw [mem_smul_set_iff_inv_smul_mem₀ hs.ne']
  constructor
  · rintro ⟨σ, h⟩
    refine ⟨σ / s, h.mono fun y hy => ?_⟩
    rw [real_inner_smul_left]
    have : s * (f x + s⁻¹ * inner ℝ ζ (y - x) - σ / s * ‖y - x‖ ^ 2) ≤ s * f y := by
      have e : s * (f x + s⁻¹ * inner ℝ ζ (y - x) - σ / s * ‖y - x‖ ^ 2) =
          s * f x + inner ℝ ζ (y - x) - σ * ‖y - x‖ ^ 2 := by field_simp
      rw [e]; exact hy
    exact le_of_mul_le_mul_left this hs
  · rintro ⟨σ, h⟩
    refine ⟨s * σ, h.mono fun y hy => ?_⟩
    rw [real_inner_smul_left] at hy
    have e : s * f x + inner ℝ ζ (y - x) - s * σ * ‖y - x‖ ^ 2 =
        s * (f x + s⁻¹ * inner ℝ ζ (y - x) - σ * ‖y - x‖ ^ 2) := by field_simp
    rw [e]; exact mul_le_mul_of_nonneg_left hy hs.le

/-- **Sum rule**: `∂_P f(x) + ∂_P g(x) ⊆ ∂_P (f + g)(x)`.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
equation (57). -/
@[blueprint "lem:add-subset-proximalSubdifferential-add"
  (title := "Sum rule")
  (latexEnv := "lemma")
  (statement := /-- $\partial_P f(x) + \partial_P g(x) \subseteq \partial_P (f + g)(x)$
    (\cref{def:proximalSubdifferential}).

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), equation (57). -/)
  (proof := /-- Add the two defining inequalities, with $\sigma = \sigma_1 + \sigma_2$. -/)]
lemma add_subset_proximalSubdifferential_add :
    proximalSubdifferential f x + proximalSubdifferential g x ⊆
      proximalSubdifferential (fun y => f y + g y) x := by
  rintro _ ⟨ζ₁, ⟨σ₁, h₁⟩, ζ₂, ⟨σ₂, h₂⟩, rfl⟩
  refine ⟨σ₁ + σ₂, ?_⟩
  filter_upwards [h₁, h₂] with y hy₁ hy₂
  rw [inner_add_left]
  linarith

end Basic

section Smooth

variable [CompleteSpace H]

/-- At a point of differentiability, the only possible proximal subgradient is the gradient. -/
@[blueprint "lem:proximalSubdifferential-subset-singleton-of-hasGradientAt"
  (title := "Proximal subgradients at a point of differentiability")
  (latexEnv := "lemma")
  (statement := /-- Let $H$ be a real Hilbert space.  If $f$ has gradient $g'$ at $x$, then
    $\partial_P f(x) \subseteq \{g'\}$ (\cref{def:proximalSubdifferential}). -/)
  (proof := /-- For $\zeta \in \partial_P f(x)$ and a direction $v$, the quotients
    $(f(x + t v) - f(x)) / t$ are at least $\langle \zeta, v \rangle - \sigma t \|v\|^2$ for small
    $t > 0$, and tend to $\langle g', v \rangle$.  So
    $\langle \zeta - g', v \rangle \le 0$ for all $v$; take $v = \zeta - g'$. -/)]
lemma proximalSubdifferential_subset_singleton_of_hasGradientAt {g' : H}
    (hf : HasGradientAt f g' x) : proximalSubdifferential f x ⊆ {g'} := by
  rintro ζ ⟨σ, h⟩
  -- `⟪ζ, v⟫ ≤ ⟪g', v⟫` for every `v`
  have key : ∀ v, inner ℝ ζ v ≤ inner ℝ g' v := by
    intro v
    have hline : HasDerivAt (fun t : ℝ => f (x + t • v)) (inner ℝ g' v) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
      have h2 := hf.hasFDerivAt
      have h3 : HasFDerivAt f (InnerProductSpace.toDual ℝ H g') (x + (0 : ℝ) • v) := by
        simpa using h2
      have := h3.comp_hasDerivAt (0 : ℝ) h1
      exact this
    have hslope := hline.tendsto_slope_zero_right
    have hmove : Tendsto (fun t : ℝ => x + t • v) (𝓝[>] 0) (𝓝 x) := by
      have : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 (x + (0:ℝ) • v)) :=
        (continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    have hlow : Tendsto (fun t : ℝ => inner ℝ ζ v - σ * t * ‖v‖ ^ 2) (𝓝[>] 0)
        (𝓝 (inner ℝ ζ v)) := by
      have : Tendsto (fun t : ℝ => inner ℝ ζ v - σ * t * ‖v‖ ^ 2) (𝓝 0)
          (𝓝 (inner ℝ ζ v - σ * 0 * ‖v‖ ^ 2)) :=
        (by fun_prop : Continuous fun t : ℝ => inner ℝ ζ v - σ * t * ‖v‖ ^ 2).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto hlow hslope ?_
    filter_upwards [hmove h, self_mem_nhdsWithin] with t ht htpos
    have htpos : (0 : ℝ) < t := htpos
    change inner ℝ ζ v - σ * t * ‖v‖ ^ 2 ≤ t⁻¹ * (f (x + (0 + t) • v) - f (x + (0 : ℝ) • v))
    rw [zero_add, zero_smul, add_zero, le_inv_mul_iff₀ htpos]
    have ht' : f x + t * inner ℝ ζ v - σ * (t * ‖v‖) ^ 2 ≤ f (x + t • v) := by
      simpa [real_inner_smul_right, norm_smul, abs_of_pos htpos] using ht
    nlinarith [ht']
  have h1 := key (ζ - g')
  rw [← sub_nonpos, ← inner_sub_left, real_inner_self_eq_norm_sq] at h1
  exact sub_eq_zero.1 (norm_eq_zero.1 (by nlinarith [norm_nonneg (ζ - g')]))

/-- For a function twice continuously differentiable at `x`, the gradient is a proximal
subgradient. -/
@[blueprint "lem:gradient-mem-proximalSubdifferential-of-contDiffAt"
  (title := "The gradient of a $C^2$ function is a proximal subgradient")
  (latexEnv := "lemma")
  (statement := /-- Let $H$ be a real Hilbert space.  If $f$ is twice continuously differentiable at
    $x$, then $\nabla f(x) \in \partial_P f(x)$ (\cref{def:proximalSubdifferential}). -/)
  (proof := /-- The derivative $f'$ is $K$-Lipschitz on a ball around $x$.  By the mean value
    inequality applied to $z \mapsto f(z) - f(x) - f'(x)(z - x)$ on the ball of radius
    $\|y - x\|$, $|f(y) - f(x) - f'(x)(y - x)| \le K \|y - x\|^2$. -/)]
lemma gradient_mem_proximalSubdifferential_of_contDiffAt (hf : ContDiffAt ℝ 2 f x) :
    gradient f x ∈ proximalSubdifferential f x := by
  obtain ⟨K, t, ht, hK⟩ := (hf.fderiv_right (m := 1) (by norm_num)).exists_lipschitzOnWith
  have hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hf.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem ht hd)
  refine ⟨K, Metric.eventually_nhds_iff.2 ⟨δ, hδ, fun y hy => ?_⟩⟩
  set r := ‖y - x‖
  have hr : r < δ := by rwa [dist_eq_norm] at hy
  have hsub : closedBall x r ⊆ ball x δ := closedBall_subset_ball hr
  -- `g z = f z - f x - f'(x) (z - x)` has derivative `f'(z) - f'(x)`, of norm at most `K r`
  have hmv := (convex_closedBall x r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun z => f z - f x - fderiv ℝ f x (z - x))
    (f' := fun z => fderiv ℝ f z - fderiv ℝ f x) (C := K * r)
    (fun z hz => by
      have hdz := ((hball (hsub hz)).2).hasFDerivAt
      have hlin : HasFDerivAt (fun z => fderiv ℝ f x (z - x)) (fderiv ℝ f x) z := by
        have := ((fderiv ℝ f x).hasFDerivAt (x := z)).sub_const (fderiv ℝ f x x)
        refine this.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
        simp [map_sub]
      exact ((hdz.sub_const (f x)).sub hlin).hasFDerivWithinAt)
    (fun z hz => by
      have := hK.dist_le_mul z (hball (hsub hz)).1 x (hball (mem_ball_self hδ)).1
      rw [dist_eq_norm, dist_eq_norm] at this
      exact this.trans (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hz) K.2))
    (mem_closedBall_self (norm_nonneg _)) (mem_closedBall_iff_norm.2 le_rfl)
  simp only [sub_self, map_zero, sub_zero] at hmv
  have hgrad : inner ℝ (gradient f x) (y - x) = fderiv ℝ f x (y - x) := by
    simp [gradient, InnerProductSpace.toDual_symm_apply]
  rw [hgrad]
  have := neg_abs_le (f y - f x - fderiv ℝ f x (y - x))
  rw [← Real.norm_eq_abs] at this
  nlinarith [hmv]

/-- **The proximal subdifferential of a `C²` function** is the gradient.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
equation (60). -/
@[blueprint "thm:proximalSubdifferential-eq-singleton-of-contDiffAt"
  (title := "Proximal subdifferential of a $C^2$ function")
  (statement := /-- Let $H$ be a real Hilbert space.  If $f$ is twice continuously differentiable at
    $x$, then $\partial_P f(x) = \{\nabla f(x)\}$ (\cref{def:proximalSubdifferential}).

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), equation (60). -/)
  (proof := /-- Combine \cref{lem:proximalSubdifferential-subset-singleton-of-hasGradientAt} and
    \cref{lem:gradient-mem-proximalSubdifferential-of-contDiffAt}. -/)]
theorem proximalSubdifferential_eq_singleton_of_contDiffAt (hf : ContDiffAt ℝ 2 f x) :
    proximalSubdifferential f x = {gradient f x} :=
  Subset.antisymm (proximalSubdifferential_subset_singleton_of_hasGradientAt
    (hf.differentiableAt (by norm_num)).hasGradientAt)
    (singleton_subset_iff.2 (gradient_mem_proximalSubdifferential_of_contDiffAt hf))

/-- **Sum rule with a `C²` summand**: equality holds when one summand is twice continuously
differentiable.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
equation (57). -/
@[blueprint "thm:proximalSubdifferential-add-eq-of-contDiffAt"
  (title := "Sum rule with a smooth summand")
  (statement := /-- Let $H$ be a real Hilbert space.  If $g$ is twice continuously differentiable at
    $x$, then $\partial_P (f + g)(x) = \partial_P f(x) + \partial_P g(x)$
    (\cref{def:proximalSubdifferential}).

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), equation (57). -/)
  (proof := /-- Apply the sum rule (\cref{lem:add-subset-proximalSubdifferential-add}) to $f + g$
    and $-g$, whose proximal subdifferential contains $-\nabla g(x)$
    (\cref{lem:gradient-mem-proximalSubdifferential-of-contDiffAt}). -/)]
theorem proximalSubdifferential_add_eq_of_contDiffAt (hg : ContDiffAt ℝ 2 g x) :
    proximalSubdifferential (fun y => f y + g y) x =
      proximalSubdifferential f x + proximalSubdifferential g x := by
  refine Subset.antisymm (fun ζ hζ => ?_) add_subset_proximalSubdifferential_add
  have hng : ContDiffAt ℝ 2 (fun y => -g y) x := hg.neg
  have hneg := gradient_mem_proximalSubdifferential_of_contDiffAt hng
  have h1 := add_subset_proximalSubdifferential_add (f := fun y => f y + g y)
    (g := fun y => -g y) (x := x) (add_mem_add hζ hneg)
  have hfun : (fun y => f y + g y + -g y) = f := by funext y; ring
  rw [hfun] at h1
  refine ⟨_, h1, gradient g x, gradient_mem_proximalSubdifferential_of_contDiffAt hg, ?_⟩
  have : gradient (fun y => -g y) x = -gradient g x := by
    simp [gradient]
  rw [this]
  change ζ + -gradient g x + gradient g x = ζ
  rw [neg_add_cancel_right]

end Smooth

section Clarke

/-- **Proximal subgradients are generalized gradients** for a function Lipschitz near `x`. -/
@[blueprint "lem:proximalSubdifferential-subset-clarkeGradient"
  (title := "Proximal subgradients are generalized gradients")
  (latexEnv := "lemma")
  (statement := /-- If $f$ is Lipschitz on a neighborhood of $x$, then
    $\partial_P f(x) \subseteq \partial f(x)$ (\cref{def:proximalSubdifferential},
    \cref{def:clarkeGradient}). -/)
  (proof := /-- For $\zeta \in \partial_P f(x)$, the quotients $(f(x + t v) - f(x)) / t$ at the base
    point $x$ are at least $\langle \zeta, v \rangle - \sigma t \|v\|^2$.  So
    $\langle \zeta, v \rangle - \varepsilon \le f^\circ(x; v)$ for every $\varepsilon > 0$
    (\cref{lem:le-clarkeDirDeriv-of-tendsto}). -/)]
lemma proximalSubdifferential_subset_clarkeGradient {K : ℝ≥0} {U : Set H} (hU : U ∈ 𝓝 x)
    (hf : LipschitzOnWith K f U) : proximalSubdifferential f x ⊆ clarkeGradient f x := by
  rintro ζ ⟨σ, h⟩ v
  refine le_of_forall_sub_le fun ε hε => ?_
  have hmove : Tendsto (fun t : ℝ => x + t • v) (𝓝[>] 0) (𝓝 x) := by
    have : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 (x + (0:ℝ) • v)) :=
      (continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, σ * t * ‖v‖ ^ 2 < ε := by
    have : Tendsto (fun t : ℝ => σ * t * ‖v‖ ^ 2) (𝓝 0) (𝓝 (σ * 0 * ‖v‖ ^ 2)) :=
      (by fun_prop : Continuous fun t : ℝ => σ * t * ‖v‖ ^ 2).tendsto 0
    exact (this.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by simpa using hε))
  refine le_clarkeDirDeriv_of_tendsto hU hf tendsto_const_nhds tendsto_id ?_
  filter_upwards [hmove h, hsmall, self_mem_nhdsWithin] with t ht hts htpos
  have htpos : (0 : ℝ) < t := htpos
  have ht' : f x + t * inner ℝ ζ v - σ * (t * ‖v‖) ^ 2 ≤ f (x + t • v) := by
    simpa [real_inner_smul_right, norm_smul, abs_of_pos htpos] using ht
  change inner ℝ ζ v - ε ≤ (f (x + t • v) - f x) / t
  rw [le_div_iff₀ htpos]
  nlinarith

end Clarke

section Convex

/-- **Proximal subgradients of a convex function** are its subgradients in the sense of convex
analysis.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
Proposition 9. -/
@[blueprint "thm:convexOn-mem-proximalSubdifferential-iff"
  (title := "Proximal subgradients of a convex function")
  (statement := /-- If $f : H \to \mathbb{R}$ is convex, then $\zeta \in \partial_P f(x)$
    (\cref{def:proximalSubdifferential}) if and only if
    $f(y) \ge f(x) + \langle \zeta, y - x \rangle$ for all $y \in H$.

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), Proposition 9. -/)
  (proof := /-- The converse direction takes $\sigma = 0$.  For the direct one, convexity gives
    $f(x + t(y - x)) \le (1 - t) f(x) + t f(y)$, and the proximal inequality at
    $x + t (y - x)$ gives $f(y) \ge f(x) + \langle \zeta, y - x \rangle - \sigma t \|y - x\|^2$
    for small $t > 0$.  Let $t \to 0^+$. -/)]
lemma ConvexOn.mem_proximalSubdifferential_iff (hf : ConvexOn ℝ univ f) :
    ζ ∈ proximalSubdifferential f x ↔ ∀ y, f x + inner ℝ ζ (y - x) ≤ f y := by
  refine ⟨fun ⟨σ, h⟩ y => ?_, fun h => ⟨0, Eventually.of_forall fun y => by simpa using h y⟩⟩
  have hmove : Tendsto (fun t : ℝ => x + t • (y - x)) (𝓝[>] 0) (𝓝 x) := by
    have : Tendsto (fun t : ℝ => x + t • (y - x)) (𝓝 0) (𝓝 (x + (0:ℝ) • (y - x))) :=
      (continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun t : ℝ => f x + inner ℝ ζ (y - x) - σ * t * ‖y - x‖ ^ 2) (𝓝[>] 0)
      (𝓝 (f x + inner ℝ ζ (y - x))) := by
    have : Tendsto (fun t : ℝ => f x + inner ℝ ζ (y - x) - σ * t * ‖y - x‖ ^ 2) (𝓝 0)
        (𝓝 (f x + inner ℝ ζ (y - x) - σ * 0 * ‖y - x‖ ^ 2)) :=
      (by fun_prop :
        Continuous fun t : ℝ => f x + inner ℝ ζ (y - x) - σ * t * ‖y - x‖ ^ 2).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [hmove h, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht htI
  obtain ⟨htpos, ht1⟩ := htI
  have hconv := hf.2 (mem_univ x) (mem_univ y) (sub_pos.2 ht1).le htpos.le (by ring)
  have e : (1 - t) • x + t • y = x + t • (y - x) := by
    rw [smul_sub, sub_smul, one_smul]; abel
  rw [e, smul_eq_mul, smul_eq_mul] at hconv
  have ht' : f x + t * inner ℝ ζ (y - x) - σ * (t * ‖y - x‖) ^ 2 ≤ f (x + t • (y - x)) := by
    simpa [real_inner_smul_right, norm_smul, abs_of_pos htpos] using ht
  have key : t * (f x + inner ℝ ζ (y - x) - σ * t * ‖y - x‖ ^ 2) ≤ t * f y := by nlinarith
  exact le_of_mul_le_mul_left key htpos


variable [FiniteDimensional ℝ H]

/-- **For a convex function the proximal subdifferential is the generalized gradient.**

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
Proposition 9. -/
@[blueprint "thm:convexOn-clarkeGradient-eq-proximalSubdifferential"
  (title := "Generalized gradient of a convex function")
  (statement := /-- Let $H$ be finite-dimensional and $f : H \to \mathbb{R}$ convex.  Then
    $\partial f(x) = \partial_P f(x)$ (\cref{def:clarkeGradient},
    \cref{def:proximalSubdifferential}).

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), Proposition 9. -/)
  (proof := /-- The function is locally Lipschitz, so
    $\partial_P f(x) \subseteq \partial f(x)$
    (\cref{lem:proximalSubdifferential-subset-clarkeGradient}).  Conversely, for
    $\zeta \in \partial f(x)$, $\langle \zeta, y - x \rangle \le f^\circ(x; y - x) \le f(y) - f(x)$
    (\cref{lem:convexOn-clarkeDirDeriv-le}), so $\zeta \in \partial_P f(x)$
    (\cref{thm:convexOn-mem-proximalSubdifferential-iff}). -/)]
theorem ConvexOn.clarkeGradient_eq_proximalSubdifferential (hf : ConvexOn ℝ univ f) :
    clarkeGradient f x = proximalSubdifferential f x := by
  have hL : LocallyLipschitz f := locallyLipschitzOn_univ.1 (hf.locallyLipschitzOn isOpen_univ)
  obtain ⟨K, U, hU, hKU⟩ := hL x
  refine Subset.antisymm (fun ζ hζ => hf.mem_proximalSubdifferential_iff.2 fun y => ?_)
    (proximalSubdifferential_subset_clarkeGradient hU hKU)
  have := (hζ (y - x)).trans (hf.clarkeDirDeriv_le (y - x) one_pos)
  simp only [one_smul, div_one, add_sub_cancel] at this
  linarith

/-- **The proximal subdifferential of a convex function is nonempty.**

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
Proposition 9. -/
@[blueprint "thm:convexOn-nonempty-proximalSubdifferential"
  (title := "Nonempty proximal subdifferential of a convex function")
  (statement := /-- Let $H$ be finite-dimensional and $f : H \to \mathbb{R}$ convex.  Then
    $\partial_P f(x)$ (\cref{def:proximalSubdifferential}) is nonempty.

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), Proposition 9. -/)
  (proof := /-- It equals $\partial f(x)$
    (\cref{thm:convexOn-clarkeGradient-eq-proximalSubdifferential}), which is nonempty
    (\cref{thm:nonempty-clarkeGradient}). -/)]
theorem ConvexOn.nonempty_proximalSubdifferential (hf : ConvexOn ℝ univ f) :
    (proximalSubdifferential f x).Nonempty := by
  obtain ⟨K, U, hU, hKU⟩ :=
    (locallyLipschitzOn_univ.1 (hf.locallyLipschitzOn isOpen_univ) : LocallyLipschitz f) x
  rw [← hf.clarkeGradient_eq_proximalSubdifferential]
  exact nonempty_clarkeGradient hU hKU

/-- **The proximal subdifferential of a convex function is compact.**

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
Proposition 9. -/
@[blueprint "thm:convexOn-isCompact-proximalSubdifferential"
  (title := "Compact proximal subdifferential of a convex function")
  (statement := /-- Let $H$ be finite-dimensional and $f : H \to \mathbb{R}$ convex.  Then
    $\partial_P f(x)$ (\cref{def:proximalSubdifferential}) is compact.

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), Proposition 9. -/)
  (proof := /-- It equals $\partial f(x)$
    (\cref{thm:convexOn-clarkeGradient-eq-proximalSubdifferential}), which is compact
    (\cref{lem:isCompact-clarkeGradient}). -/)]
theorem ConvexOn.isCompact_proximalSubdifferential (hf : ConvexOn ℝ univ f) :
    IsCompact (proximalSubdifferential f x) := by
  obtain ⟨K, U, hU, hKU⟩ :=
    (locallyLipschitzOn_univ.1 (hf.locallyLipschitzOn isOpen_univ) : LocallyLipschitz f) x
  rw [← hf.clarkeGradient_eq_proximalSubdifferential]
  exact isCompact_clarkeGradient hU hKU

/-- **The proximal subdifferential of a convex function is upper semicontinuous.**

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
Proposition 9. -/
@[blueprint "thm:convexOn-upperHemicontinuousAt-proximalSubdifferential"
  (title := "Upper semicontinuity of the proximal subdifferential of a convex function")
  (statement := /-- Let $H$ be finite-dimensional and $f : H \to \mathbb{R}$ convex.  Then
    $\partial_P f$ (\cref{def:proximalSubdifferential}) is upper semicontinuous at every
    point.

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), Proposition 9. -/)
  (proof := /-- It equals $\partial f$
    (\cref{thm:convexOn-clarkeGradient-eq-proximalSubdifferential}), which is upper
    semicontinuous (\cref{thm:upperHemicontinuousAt-clarkeGradient}). -/)]
theorem ConvexOn.upperHemicontinuousAt_proximalSubdifferential (hf : ConvexOn ℝ univ f) :
    UpperHemicontinuousAt (proximalSubdifferential f) x := by
  obtain ⟨K, U, hU, hKU⟩ :=
    (locallyLipschitzOn_univ.1 (hf.locallyLipschitzOn isOpen_univ) : LocallyLipschitz f) x
  have e : proximalSubdifferential f = clarkeGradient f :=
    funext fun _ => hf.clarkeGradient_eq_proximalSubdifferential.symm
  rw [e]
  exact upperHemicontinuousAt_clarkeGradient hU hKU

/-- **The proximal subdifferential of a convex function is locally bounded.**

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
Proposition 9. -/
@[blueprint "thm:convexOn-isLocallyBounded-proximalSubdifferential"
  (title := "Local boundedness of the proximal subdifferential of a convex function")
  (statement := /-- Let $H$ be finite-dimensional and $f : H \to \mathbb{R}$ convex.  Then
    $\partial_P f$ (\cref{def:proximalSubdifferential}) is locally bounded
    (\cref{def:isLocallyBounded}).

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), Proposition 9. -/)
  (proof := /-- It equals $\partial f$
    (\cref{thm:convexOn-clarkeGradient-eq-proximalSubdifferential}), which is locally bounded
    (\cref{lem:isLocallyBounded-clarkeGradient}). -/)]
theorem ConvexOn.isLocallyBounded_proximalSubdifferential (hf : ConvexOn ℝ univ f) :
    IsLocallyBounded (proximalSubdifferential f) := by
  have e : proximalSubdifferential f = clarkeGradient f :=
    funext fun _ => hf.clarkeGradient_eq_proximalSubdifferential.symm
  rw [e]
  exact isLocallyBounded_clarkeGradient
    (locallyLipschitzOn_univ.1 (hf.locallyLipschitzOn isOpen_univ))

/-- **The proximal subdifferential of a differentiable convex function** is the gradient.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
Proposition 9. -/
@[blueprint "thm:convexOn-proximalSubdifferential-eq-singleton-of-hasGradientAt"
  (title := "Proximal subdifferential of a differentiable convex function")
  (statement := /-- Let $H$ be finite-dimensional and $f : H \to \mathbb{R}$ convex.  If $f$ has
    gradient $g'$ at $x$, then $\partial_P f(x) = \{g'\}$ (\cref{def:proximalSubdifferential}).

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), Proposition 9. -/)
  (proof := /-- The set is nonempty (\cref{thm:convexOn-nonempty-proximalSubdifferential}) and
    contained in $\{g'\}$
    (\cref{lem:proximalSubdifferential-subset-singleton-of-hasGradientAt}). -/)]
theorem ConvexOn.proximalSubdifferential_eq_singleton_of_hasGradientAt (hf : ConvexOn ℝ univ f)
    {g' : H} (hg : HasGradientAt f g' x) : proximalSubdifferential f x = {g'} :=
  (subset_singleton_iff_eq.1
    (proximalSubdifferential_subset_singleton_of_hasGradientAt hg)).resolve_left
      hf.nonempty_proximalSubdifferential.ne_empty

/-- **Critical points of a convex function are its global minimizers.**

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
critical points. -/
@[blueprint "thm:convexOn-isClarkeCritical-iff"
  (title := "Critical points of a convex function")
  (statement := /-- Let $H$ be finite-dimensional and $f : H \to \mathbb{R}$ convex.  Then
    $0 \in \partial f(x)$ (\cref{def:isClarkeCritical}) if and only if $x$ is a global minimizer
    of $f$.

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), critical points. -/)
  (proof := /-- By \cref{thm:convexOn-clarkeGradient-eq-proximalSubdifferential} and
    \cref{thm:convexOn-mem-proximalSubdifferential-iff}, $0 \in \partial f(x)$ if and only if
    $f(y) \ge f(x)$ for all $y$. -/)]
theorem ConvexOn.isClarkeCritical_iff (hf : ConvexOn ℝ univ f) :
    IsClarkeCritical f x ↔ ∀ y, f x ≤ f y := by
  rw [IsClarkeCritical, hf.clarkeGradient_eq_proximalSubdifferential,
    hf.mem_proximalSubdifferential_iff]
  simp

end Convex
