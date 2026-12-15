/-
Copyright (c) 2026 Francesco Bullo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Francesco Bullo
-/
module

public import ControlLib.Analysis.Nonsmooth.ClarkeGradient
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Convex.Continuous
public import Architect

/-!
# Regular functions

A function `f : E → ℝ` is **regular** at `x` (in the sense of Clarke) when, in every direction
`v`, the right directional derivative `lim_{h → 0⁺} (f (x + h • v) - f x) / h` exists and equals
the generalized directional derivative `clarkeDirDeriv f x v`.  Continuously differentiable and
convex functions are regular, `-|x|` is not.

## Main results

* `IsClarkeRegularAt.eq_clarkeDirDeriv_of_hasDerivAt`: along a curve `γ` with `γ′(t) = w`, if
  `f` is Lipschitz near `γ t` and regular there, the derivative of `f ∘ γ` at `t` is
  `clarkeDirDeriv f (γ t) w`.
* `IsClarkeRegularAt.inner_eq_of_hasDerivAt`: the same derivative equals `⟪ζ, w⟫` for every `ζ`
  in the generalized gradient of `f` at `γ t`.  This is the pointwise core of the monotonicity
  of nonsmooth Lyapunov functions along solutions of differential inclusions.
* `ConvexOn.clarkeDirDeriv_le`, `ConvexOn.isClarkeRegularAt`: for a convex function on a
  finite-dimensional space, every difference quotient from `x` bounds the generalized directional
  derivative from above, and the function is regular.
-/

@[expose] public section

open Set Filter Topology Metric
open scoped NNReal

variable {E : Type*}

section Normed

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x : E} {K : ℝ≥0} {U : Set E}

/-- A function `f` is **regular** at `x` when, for every direction `v`, the right directional
derivative `lim_{h → 0⁺} (f (x + h • v) - f x) / h` exists and equals the generalized
directional derivative `clarkeDirDeriv f x v`.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
regular functions. -/
@[blueprint "def:isClarkeRegularAt"
  (title := "Regular function")
  (statement := /-- A function $f : E \to \mathbb{R}$ is \emph{regular} at $x$ when, for every
    $v \in E$, the right directional derivative
    \[ f'(x; v) = \lim_{h \to 0^+} \frac{f(x + h v) - f(x)}{h} \]
    exists and equals $f^\circ(x; v)$ (\cref{def:clarkeDirDeriv}).

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), regular functions. -/)]
def IsClarkeRegularAt (f : E → ℝ) (x : E) : Prop :=
  ∀ v, Tendsto (fun h : ℝ => (f (x + h • v) - f x) / h) (𝓝[>] 0) (𝓝 (clarkeDirDeriv f x v))

/-- **Strictly differentiable functions are regular**, in particular continuously differentiable
ones.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
regular functions. -/
@[blueprint "lem:isClarkeRegularAt-of-hasStrictFDerivAt"
  (title := "Strictly differentiable functions are regular")
  (latexEnv := "lemma")
  (statement := /-- If $f$ is strictly differentiable at $x$, then $f$ is regular at $x$
    (\cref{def:isClarkeRegularAt}).

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), regular functions. -/)
  (proof := /-- The difference quotients converge to $f'(v)$ as $y \to x$ and $h \to 0^+$
    (\cref{lem:hasStrictFDerivAt-tendsto-sub-div}), hence also along $y = x$, and $f'(v)$ is
    $f^\circ(x; v)$ (\cref{lem:clarkeDirDeriv-eq-of-hasStrictFDerivAt}). -/)]
lemma isClarkeRegularAt_of_hasStrictFDerivAt {f' : E →L[ℝ] ℝ} (hf : HasStrictFDerivAt f f' x) :
    IsClarkeRegularAt f x := fun v => by
  rw [clarkeDirDeriv_eq_of_hasStrictFDerivAt hf]
  exact (hf.tendsto_sub_div v).comp (tendsto_const_nhds.prodMk tendsto_id)

/-- **Derivative along a curve.**  If `f` is Lipschitz near `γ t` and regular there, and the
curve `γ` and the composition `f ∘ γ` have derivatives `w` and `d` at `t`, then
`d = clarkeDirDeriv f (γ t) w`. -/
@[blueprint "lem:isClarkeRegularAt-eq-clarkeDirDeriv-of-hasDerivAt"
  (title := "Derivative of a regular function along a curve")
  (latexEnv := "lemma")
  (statement := /-- Let $f$ be Lipschitz on a neighborhood of $\gamma(t)$ and regular at
    $\gamma(t)$ (\cref{def:isClarkeRegularAt}).  If $\gamma'(t) = w$ and
    $(f \circ \gamma)'(t) = d$, then $d = f^\circ(\gamma(t); w)$. -/)
  (proof := /-- For small $h > 0$, $f(\gamma(t + h))$ and $f(\gamma(t) + h w)$ differ by at most
    $K \|\gamma(t + h) - \gamma(t) - h w\|$, which is $o(h)$.  So the right difference
    quotients of $f$ at $\gamma(t)$ in the direction $w$ converge to $d$, and by regularity
    also to $f^\circ(\gamma(t); w)$. -/)]
lemma IsClarkeRegularAt.eq_clarkeDirDeriv_of_hasDerivAt {γ : ℝ → E} {t d : ℝ} {w : E}
    (hreg : IsClarkeRegularAt f (γ t)) (hU : U ∈ 𝓝 (γ t)) (hf : LipschitzOnWith K f U)
    (hγ : HasDerivAt γ w t) (hd : HasDerivAt (fun s => f (γ s)) d t) :
    d = clarkeDirDeriv f (γ t) w := by
  set p := γ t with hp
  have h1 : Tendsto (fun h : ℝ => h⁻¹ • (f (γ (t + h)) - f p)) (𝓝[>] 0) (𝓝 d) :=
    hd.tendsto_slope_zero_right
  have hγs : Tendsto (fun h : ℝ => ‖h⁻¹ • (γ (t + h) - p) - w‖) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hγ.tendsto_slope_zero_right.sub_const w).norm
  have hc1 : Tendsto (fun h : ℝ => γ (t + h)) (𝓝[>] 0) (𝓝 p) :=
    hγ.continuousAt.tendsto.comp
      (((continuous_const.add continuous_id).tendsto' 0 t (by simp)).mono_left nhdsWithin_le_nhds)
  have hc2 : Tendsto (fun h : ℝ => p + h • w) (𝓝[>] 0) (𝓝 p) :=
    ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 p
      (by simp [hp])).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun h : ℝ => (f (γ (t + h)) - f (p + h • w)) / h) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hγs.const_mul (K : ℝ))
    filter_upwards [hc1 hU, hc2 hU, self_mem_nhdsWithin] with h hh1 hh2 hh3
    have hh : 0 < h := hh3
    have hdist := hf.dist_le_mul _ hh1 _ hh2
    have hab : γ (t + h) - (p + h • w) = h • (h⁻¹ • (γ (t + h) - p) - w) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hh.ne', one_smul]
      abel
    rw [Real.dist_eq, dist_eq_norm, hab, norm_smul, Real.norm_of_nonneg hh.le] at hdist
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hh, div_le_iff₀ hh]
    calc |f (γ (t + h)) - f (p + h • w)| ≤ K * (h * ‖h⁻¹ • (γ (t + h) - p) - w‖) := hdist
      _ = K * ‖h⁻¹ • (γ (t + h) - p) - w‖ * h := by ring
  have h3 : Tendsto (fun h : ℝ => (f (p + h • w) - f p) / h) (𝓝[>] 0) (𝓝 (d - 0)) := by
    refine (h1.sub h2).congr fun h => ?_
    simp only [smul_eq_mul, div_eq_inv_mul]
    ring
  exact tendsto_nhds_unique (by simpa using h3) (hreg w)

/-- Subtracting a constant preserves regularity. -/
@[blueprint "lem:isClarkeRegularAt-sub-const"
  (title := "Regularity of a shifted function")
  (latexEnv := "lemma")
  (statement := /-- If $f$ is regular at $x$ (\cref{def:isClarkeRegularAt}), then so is
    $y \mapsto f(y) - c$ for every $c \in \mathbb{R}$. -/)
  (proof := /-- The difference quotients and the generalized directional derivatives of the two
    functions coincide (\cref{lem:clarkeDirDeriv-sub-const}). -/)]
lemma IsClarkeRegularAt.sub_const (hf : IsClarkeRegularAt f x) (c : ℝ) :
    IsClarkeRegularAt (fun y => f y - c) x := by
  intro v
  simpa only [clarkeDirDeriv_sub_const, sub_sub_sub_cancel_right] using hf v

/-- The difference quotients of a convex function are nondecreasing in the step. -/
@[blueprint "lem:convexOn-sub-div-le-sub-div"
  (title := "Difference quotients of a convex function")
  (latexEnv := "lemma")
  (statement := /-- If $f$ is convex and $0 < h \le l$, then
    $(f(y + h v) - f(y)) / h \le (f(y + l v) - f(y)) / l$. -/)
  (proof := /-- The point $y + h v$ is the convex combination $(1 - h/l)\, y + (h/l)(y + l v)$. -/)]
lemma ConvexOn.sub_div_le_sub_div (hf : ConvexOn ℝ univ f) (y v : E) {h l : ℝ} (hh : 0 < h)
    (hhl : h ≤ l) : (f (y + h • v) - f y) / h ≤ (f (y + l • v) - f y) / l := by
  have hl : 0 < l := hh.trans_le hhl
  have hconv := hf.2 (mem_univ y) (mem_univ (y + l • v))
    (show (0 : ℝ) ≤ 1 - h / l from sub_nonneg.2 ((div_le_one hl).2 hhl))
    (show (0 : ℝ) ≤ h / l from div_nonneg hh.le hl.le) (show 1 - h / l + h / l = 1 by ring)
  have e : (1 - h / l) • y + (h / l) • (y + l • v) = y + h • v := by
    rw [smul_add, smul_smul, div_mul_cancel₀ _ hl.ne', sub_smul, one_smul]; abel
  rw [e, smul_eq_mul, smul_eq_mul] at hconv
  rw [div_le_div_iff₀ hh hl]
  have := mul_le_mul_of_nonneg_left hconv hl.le
  have e2 : l * ((1 - h / l) * f y + h / l * f (y + l • v)) =
      (l - h) * f y + h * f (y + l • v) := by
    field_simp
  rw [e2] at this
  nlinarith

/-- For a convex function, the generalized directional derivative is at most every difference
quotient from `x`. -/
@[blueprint "lem:convexOn-clarkeDirDeriv-le"
  (title := "Generalized directional derivative of a convex function")
  (latexEnv := "lemma")
  (statement := /-- Let $E$ be finite-dimensional and $f : E \to \mathbb{R}$ convex.  For every
    $l > 0$, $f^\circ(x; v) \le (f(x + l v) - f(x)) / l$ (\cref{def:clarkeDirDeriv}). -/)
  (proof := /-- The function is locally Lipschitz.  For base points $y$ near $x$ and steps
    $h \le l$, the quotient at $(y, h)$ is at most the quotient at $(y, l)$
    (\cref{lem:convexOn-sub-div-le-sub-div}), which is continuous in $y$
    (\cref{lem:clarkeDirDeriv-le-of-eventually-le}). -/)]
lemma ConvexOn.clarkeDirDeriv_le [FiniteDimensional ℝ E] (hf : ConvexOn ℝ univ f) (v : E)
    {l : ℝ} (hl : 0 < l) : clarkeDirDeriv f x v ≤ (f (x + l • v) - f x) / l := by
  have hL : LocallyLipschitz f := locallyLipschitzOn_univ.1 (hf.locallyLipschitzOn isOpen_univ)
  obtain ⟨K, U, hU, hKU⟩ := hL x
  have hcont : Continuous f := hL.continuous
  have hg : Tendsto (fun p : E × ℝ => (f (p.1 + l • v) - f p.1) / l) (𝓝 x ×ˢ 𝓝[>] 0)
      (𝓝 ((f (x + l • v) - f x) / l)) :=
    ((by fun_prop : Continuous fun y : E => (f (y + l • v) - f y) / l).tendsto x).comp
      tendsto_fst
  refine le_of_forall_gt fun c hc => ?_
  obtain ⟨d, hd, hdc⟩ := exists_between hc
  refine (clarkeDirDeriv_le_of_eventually_le hU hKU ?_).trans_lt hdc
  filter_upwards [hg.eventually (gt_mem_nhds hd), tendsto_snd.eventually (Ioc_mem_nhdsGT hl)]
    with p h1 h2
  exact (hf.sub_div_le_sub_div p.1 v h2.1 h2.2).trans h1.le

/-- **Convex functions are regular.**

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
regular functions. -/
@[blueprint "thm:convexOn-isClarkeRegularAt"
  (title := "Convex functions are regular")
  (statement := /-- Let $E$ be finite-dimensional.  A convex function $f : E \to \mathbb{R}$ is
    regular at every point (\cref{def:isClarkeRegularAt}).

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), regular functions. -/)
  (proof := /-- The quotients $(f(x + h v) - f(x)) / h$ are at least $f^\circ(x; v)$
    (\cref{lem:convexOn-clarkeDirDeriv-le}).  Above $f^\circ(x; v)$, the quotients at base points
    near $x$ and small steps are eventually smaller
    (\cref{lem:eventually-lt-of-clarkeDirDeriv-lt}), in particular at the base point $x$. -/)]
theorem ConvexOn.isClarkeRegularAt [FiniteDimensional ℝ E] (hf : ConvexOn ℝ univ f) :
    IsClarkeRegularAt f x := by
  intro v
  have hL : LocallyLipschitz f := locallyLipschitzOn_univ.1 (hf.locallyLipschitzOn isOpen_univ)
  obtain ⟨K, U, hU, hKU⟩ := hL x
  have hx : Tendsto (fun h : ℝ => (x, h)) (𝓝[>] 0) (𝓝 x ×ˢ 𝓝[>] 0) :=
    tendsto_const_nhds.prodMk tendsto_id
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact ha.trans_le (hf.clarkeDirDeriv_le v hh)
  · exact hx.eventually (eventually_lt_of_clarkeDirDeriv_lt hU hKU hb)

end Normed

section Inner

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E → ℝ} {K : ℝ≥0} {U : Set E}

/-- **Derivative along a curve, with generalized gradients.**  If `f` is Lipschitz near `γ t` and
regular there, and `γ` and `f ∘ γ` have derivatives `w` and `d` at `t`, then `⟪ζ, w⟫ = d` for
every `ζ` in the generalized gradient of `f` at `γ t`. -/
@[blueprint "lem:isClarkeRegularAt-inner-eq-of-hasDerivAt"
  (title := "Generalized gradients along a curve")
  (latexEnv := "lemma")
  (statement := /-- Let $f$ be Lipschitz on a neighborhood of $\gamma(t)$ and regular at
    $\gamma(t)$ (\cref{def:isClarkeRegularAt}).  If $\gamma'(t) = w$ and
    $(f \circ \gamma)'(t) = d$, then $\langle \zeta, w \rangle = d$ for every
    $\zeta \in \partial f(\gamma(t))$ (\cref{def:clarkeGradient}). -/)
  (proof := /-- By \cref{lem:isClarkeRegularAt-eq-clarkeDirDeriv-of-hasDerivAt} applied to
    $\gamma$ and to $s \mapsto \gamma(-s)$ at $-t$, $d = f^\circ(\gamma(t); w)$ and
    $-d = f^\circ(\gamma(t); -w)$.  For $\zeta \in \partial f(\gamma(t))$ the first gives
    $\langle \zeta, w \rangle \le d$ and the second $-\langle \zeta, w \rangle \le -d$. -/)]
lemma IsClarkeRegularAt.inner_eq_of_hasDerivAt {γ : ℝ → E} {t d : ℝ} {w ζ : E}
    (hreg : IsClarkeRegularAt f (γ t)) (hU : U ∈ 𝓝 (γ t)) (hf : LipschitzOnWith K f U)
    (hγ : HasDerivAt γ w t) (hd : HasDerivAt (fun s => f (γ s)) d t)
    (hζ : ζ ∈ clarkeGradient f (γ t)) : inner ℝ ζ w = d := by
  have hA := hreg.eq_clarkeDirDeriv_of_hasDerivAt hU hf hγ hd
  have hγ' : HasDerivAt (fun s => γ (-s)) (-w) (-t) := by
    have h := HasDerivAt.scomp (-t) (h := fun s : ℝ => -s)
      (by rwa [neg_neg] : HasDerivAt γ w (-(-t))) (hasDerivAt_neg (-t))
    simpa [Function.comp_def] using h
  have hd' : HasDerivAt (fun s => f (γ (-s))) (-d) (-t) := by
    have h := HasDerivAt.scomp (-t) (h := fun s : ℝ => -s)
      (by rwa [neg_neg] : HasDerivAt (fun s => f (γ s)) d (-(-t))) (hasDerivAt_neg (-t))
    simpa [Function.comp_def] using h
  have hB := IsClarkeRegularAt.eq_clarkeDirDeriv_of_hasDerivAt (γ := fun s => γ (-s)) (t := -t)
    (by simpa using hreg) (by simpa using hU) hf hγ' hd'
  simp only [neg_neg] at hB
  have h1 := hζ w
  have h2 := hζ (-w)
  rw [inner_neg_right, ← hB] at h2
  rw [← hA] at h1
  linarith

end Inner
