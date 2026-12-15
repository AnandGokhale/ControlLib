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
* `IsClarkeRegularAt.add`, `IsClarkeRegularAt.const_mul`, `isClarkeRegularAt_iSup`: sums,
  nonnegative multiples and finite maxima of regular functions are regular.
* `IsClarkeRegularAt.clarkeGradient_add`, `clarkeGradient_iSup_eq`, `clarkeGradient_iInf_eq`: for
  regular functions the sum and max-min rules for the generalized gradient hold with equality.
-/

@[expose] public section

open Set Filter Topology Metric
open scoped NNReal Pointwise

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

section Calculus

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ} {x : E} {K K' : ℝ≥0}
  {U U' : Set E}

/-- A limit of the right difference quotients at `x` is at most the generalized directional
derivative. -/
@[blueprint "lem:le-clarkeDirDeriv-of-tendsto-right"
  (title := "Right directional derivative below the generalized one")
  (latexEnv := "lemma")
  (statement := /-- If $f$ is Lipschitz on a neighborhood of $x$ and $(f(x + h v) - f(x)) / h \to d$
    as $h \to 0^+$, then $d \le f^\circ(x; v)$ (\cref{def:clarkeDirDeriv}). -/)
  (proof := /-- Take the base point $y = x$ in \cref{lem:le-clarkeDirDeriv-of-tendsto}. -/)]
lemma le_clarkeDirDeriv_of_tendsto_right {v : E} {d : ℝ} (hU : U ∈ 𝓝 x)
    (hf : LipschitzOnWith K f U)
    (hd : Tendsto (fun h : ℝ => (f (x + h • v) - f x) / h) (𝓝[>] 0) (𝓝 d)) :
    d ≤ clarkeDirDeriv f x v :=
  le_of_forall_lt_imp_le_of_dense fun _ hc =>
    le_clarkeDirDeriv_of_tendsto hU hf tendsto_const_nhds tendsto_id
    ((hd.eventually (lt_mem_nhds hc)).mono fun _ h => h.le)

/-- For regular functions the generalized directional derivative of a sum is the sum. -/
@[blueprint "lem:isClarkeRegularAt-clarkeDirDeriv-fun-add"
  (title := "Generalized directional derivative of a sum of regular functions")
  (latexEnv := "lemma")
  (statement := /-- If $f$ and $g$ are Lipschitz on neighborhoods of $x$ and regular at $x$
    (\cref{def:isClarkeRegularAt}), then $(f + g)^\circ(x; v) = f^\circ(x; v) + g^\circ(x; v)$. -/)
  (proof := /-- The upper bound is \cref{lem:clarkeDirDeriv-fun-add-le}. The right quotients of $f +
    g$ converge to $f^\circ(x; v) + g^\circ(x; v)$, which gives the lower bound
    (\cref{lem:le-clarkeDirDeriv-of-tendsto-right}). -/)]
lemma IsClarkeRegularAt.clarkeDirDeriv_fun_add (hf' : IsClarkeRegularAt f x)
    (hg' : IsClarkeRegularAt g x) (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U) (hU' : U' ∈ 𝓝 x)
    (hg : LipschitzOnWith K' g U') (v : E) :
    clarkeDirDeriv (fun y => f y + g y) x v = clarkeDirDeriv f x v + clarkeDirDeriv g x v := by
  refine le_antisymm (clarkeDirDeriv_fun_add_le hU hf hU' hg v)
    (le_clarkeDirDeriv_of_tendsto_right (inter_mem hU hU')
      ((hf.mono inter_subset_left).add (hg.mono inter_subset_right)) ?_)
  refine ((hf' v).add (hg' v)).congr fun h => ?_
  ring

/-- A sum of regular functions is regular.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008), equation
(39). -/
@[blueprint "lem:isClarkeRegularAt-add"
  (title := "Sums of regular functions are regular")
  (latexEnv := "lemma")
  (statement := /-- If $f$ and $g$ are Lipschitz on neighborhoods of $x$ and regular at $x$, then $f
    + g$ is regular at $x$ (\cref{def:isClarkeRegularAt}).

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), equation (39). -/)
  (proof := /-- The right quotients of $f + g$ converge to $f^\circ(x; v) + g^\circ(x; v) = (f +
    g)^\circ(x; v)$ (\cref{lem:isClarkeRegularAt-clarkeDirDeriv-fun-add}). -/)]
lemma IsClarkeRegularAt.add (hf' : IsClarkeRegularAt f x) (hg' : IsClarkeRegularAt g x)
    (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U) (hU' : U' ∈ 𝓝 x)
    (hg : LipschitzOnWith K' g U') : IsClarkeRegularAt (fun y => f y + g y) x := fun v => by
  rw [hf'.clarkeDirDeriv_fun_add hg' hU hf hU' hg]
  refine ((hf' v).add (hg' v)).congr fun h => ?_
  ring

/-- A nonnegative multiple of a regular function is regular. -/
@[blueprint "lem:isClarkeRegularAt-const-mul"
  (title := "Nonnegative multiples of regular functions are regular")
  (latexEnv := "lemma")
  (statement := /-- If $f$ is Lipschitz on a neighborhood of $x$ and regular at $x$
    (\cref{def:isClarkeRegularAt}), and $s \ge 0$, then $s f$ is regular at $x$. -/)
  (proof := /-- For $s = 0$ every quotient vanishes. For $s > 0$ the quotients and the generalized
    directional derivative scale by $s$ (\cref{lem:clarkeDirDeriv-const-mul}). -/)]
lemma IsClarkeRegularAt.const_mul (hf' : IsClarkeRegularAt f x) {s : ℝ} (hs : 0 ≤ s)
    (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U) : IsClarkeRegularAt (fun y => s * f y) x :=
  fun v => by
  rcases hs.eq_or_lt with rfl | hs
  · simp [clarkeDirDeriv]
  · rw [clarkeDirDeriv_const_mul hs hU hf]
    refine ((hf' v).const_mul s).congr fun h => ?_
    ring

end Calculus

section MaxMin

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {K : ℝ≥0} {U : Set E}
  {ι : Type*} [Finite ι] [Nonempty ι] {f : ι → E → ℝ}

/-- If `f i` is active at `x` and regular there, its generalized directional derivative is at most
that of the maximum. -/
@[blueprint "lem:clarkeDirDeriv-le-clarkeDirDeriv-iSup"
  (title := "Active regular functions below the maximum")
  (latexEnv := "lemma")
  (statement := /-- Let $f_1, \dots, f_m$ be $K$-Lipschitz on a neighborhood of $x$. If $f_i(x) =
    f_{\max}(x)$ and $f_i$ is regular at $x$ (\cref{def:isClarkeRegularAt}), then $f_i^\circ(x; v)
    \le f_{\max}^\circ(x; v)$. -/)
  (proof := /-- Since $f_i(x) = f_{\max}(x)$ and $f_i \le f_{\max}$, the right quotient of
    $f_{\max}$ at $x$ is at least that of $f_i$, which converges to $f_i^\circ(x; v)$. Use
    \cref{lem:le-clarkeDirDeriv-of-tendsto}. -/)]
lemma clarkeDirDeriv_le_clarkeDirDeriv_iSup (hU : U ∈ 𝓝 x)
    (hf : ∀ i, LipschitzOnWith K (f i) U) {i : ι} (hi : f i x = ⨆ j, f j x)
    (hreg : IsClarkeRegularAt (f i) x) (v : E) :
    clarkeDirDeriv (f i) x v ≤ clarkeDirDeriv (fun y => ⨆ j, f j y) x v :=
  le_of_forall_lt_imp_le_of_dense fun _ hc => le_clarkeDirDeriv_of_tendsto hU
    (lipschitzOnWith_iSup hf) tendsto_const_nhds tendsto_id <| by
    filter_upwards [(hreg v).eventually (lt_mem_nhds hc), self_mem_nhdsWithin] with h h1 h2
    refine h1.le.trans (div_le_div_of_nonneg_right ?_ (le_of_lt h2))
    have := le_ciSup (Set.finite_range fun j => f j (x + h • v)).bddAbove i
    simp only [id] at this ⊢
    linarith

/-- If `f i` is active for the minimum at `x` and `-f i` is regular there, the generalized
directional derivative of `f i` is at most that of the minimum. -/
@[blueprint "lem:clarkeDirDeriv-le-clarkeDirDeriv-iInf"
  (title := "Active functions below the minimum")
  (latexEnv := "lemma")
  (statement := /-- Let $f_1, \dots, f_m$ be $K$-Lipschitz on a neighborhood of $x$. If $f_i(x) =
    f_{\min}(x)$ and $-f_i$ is regular at $x$ (\cref{def:isClarkeRegularAt}), then $f_i^\circ(x; v)
    \le f_{\min}^\circ(x; v)$. -/)
  (proof := /-- By \cref{lem:clarkeDirDeriv-neg}, $f_i^\circ(x; v) = (-f_i)^\circ(x; -v)$, the limit
    of $(f_i(x) - f_i(x - h v)) / h$. With base points $x - h v$, the quotient of $f_{\min}$ is at
    least this, since $f_{\min}(x) = f_i(x)$ and $f_{\min} \le f_i$
    (\cref{lem:le-clarkeDirDeriv-of-tendsto}). -/)]
lemma clarkeDirDeriv_le_clarkeDirDeriv_iInf (hU : U ∈ 𝓝 x)
    (hf : ∀ i, LipschitzOnWith K (f i) U) {i : ι} (hi : f i x = ⨅ j, f j x)
    (hreg : IsClarkeRegularAt (fun y => -f i y) x) (v : E) :
    clarkeDirDeriv (f i) x v ≤ clarkeDirDeriv (fun y => ⨅ j, f j y) x v := by
  have hfi : LipschitzOnWith K (fun y => -f i y) U := (hf i).neg
  have e : clarkeDirDeriv (f i) x v = clarkeDirDeriv (fun y => -f i y) x (-v) := by
    rw [clarkeDirDeriv_neg hU (hf i), neg_neg]
  rw [e]
  have hmove : Tendsto (fun h : ℝ => x - h • v) (𝓝[>] 0) (𝓝 x) := by
    have h := ((tendsto_id (x := 𝓝[>] (0 : ℝ))).mono_right nhdsWithin_le_nhds).smul_const v
    simpa using tendsto_const_nhds.sub h
  refine le_of_forall_lt_imp_le_of_dense fun _ hc => le_clarkeDirDeriv_of_tendsto hU
    (lipschitzOnWith_iInf hf) hmove tendsto_id ?_
  filter_upwards [(hreg (-v)).eventually (lt_mem_nhds hc), self_mem_nhdsWithin] with h h1 h2
  refine h1.le.trans (div_le_div_of_nonneg_right ?_ (le_of_lt h2))
  have := ciInf_le (Set.finite_range fun j => f j (x - h • v)).bddBelow i
  simp only [id, smul_neg, sub_add_cancel, ← sub_eq_add_neg] at this ⊢
  linarith

/-- **A finite maximum of regular functions is regular**, if the functions active at `x` are.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
Proposition 7. -/
@[blueprint "thm:isClarkeRegularAt-iSup"
  (title := "Maxima of regular functions are regular")
  (statement := /-- Let $f_1, \dots, f_m$ be $K$-Lipschitz on a neighborhood of $x$. If $f_i$ is
    regular at $x$ (\cref{def:isClarkeRegularAt}) for every $i$ with $f_i(x) = f_{\max}(x)$, then
    $f_{\max}$ is regular at $x$.

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), Proposition 7. -/)
  (proof := /-- Let $i$ maximize $f_i^\circ(x; v)$ over the active indices. Then $f_{\max}^\circ(x;
    v) \le f_i^\circ(x; v)$ (\cref{lem:clarkeDirDeriv-iSup-le}). The right quotients of $f_{\max}$
    at $x$ lie above those of $f_i$, which converge to $f_i^\circ(x; v)$, and are eventually below
    any number above $f_{\max}^\circ(x; v)$ (\cref{lem:eventually-lt-of-clarkeDirDeriv-lt}). -/)]
theorem isClarkeRegularAt_iSup (hU : U ∈ 𝓝 x) (hf : ∀ i, LipschitzOnWith K (f i) U)
    (hreg : ∀ i, f i x = ⨆ j, f j x → IsClarkeRegularAt (f i) x) :
    IsClarkeRegularAt (fun y => ⨆ i, f i y) x := fun v => by
  obtain ⟨i₀, hi₀⟩ := exists_eq_ciSup_of_finite (f := fun j => f j x)
  obtain ⟨i, hi, himax⟩ := Set.exists_max_image {i | f i x = ⨆ j, f j x}
    (fun i => clarkeDirDeriv (f i) x v) (Set.toFinite _) ⟨i₀, hi₀⟩
  have hle := clarkeDirDeriv_iSup_le hU hf (c := clarkeDirDeriv (f i) x v) fun j hj => himax j hj
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [((hreg i hi) v).eventually (lt_mem_nhds (ha.trans_le hle)),
      self_mem_nhdsWithin] with h h1 h2
    refine h1.trans_le (div_le_div_of_nonneg_right ?_ (le_of_lt h2))
    have := le_ciSup (Set.finite_range fun j => f j (x + h • v)).bddAbove i
    simp only [mem_ofPred_eq] at hi this ⊢
    linarith
  · exact (tendsto_const_nhds.prodMk tendsto_id).eventually
      (eventually_lt_of_clarkeDirDeriv_lt hU (lipschitzOnWith_iSup hf) ha)

/-- **Minus a finite minimum is regular** if `-f i` is regular for every function active at `x`.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
Proposition 7. -/
@[blueprint "thm:isClarkeRegularAt-neg-iInf"
  (title := "Minus a minimum of functions is regular")
  (statement := /-- Let $f_1, \dots, f_m$ be $K$-Lipschitz on a neighborhood of $x$. If $-f_i$ is
    regular at $x$ (\cref{def:isClarkeRegularAt}) for every $i$ with $f_i(x) = f_{\min}(x)$, then
    $-f_{\min}$ is regular at $x$.

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), Proposition 7. -/)
  (proof := /-- As in \cref{thm:isClarkeRegularAt-iSup}, using $(-f_{\min})^\circ(x; v) =
    f_{\min}^\circ(x; -v)$ (\cref{lem:clarkeDirDeriv-neg}) and \cref{lem:clarkeDirDeriv-iInf-le}.
    -/)]
theorem isClarkeRegularAt_neg_iInf (hU : U ∈ 𝓝 x) (hf : ∀ i, LipschitzOnWith K (f i) U)
    (hreg : ∀ i, f i x = ⨅ j, f j x → IsClarkeRegularAt (fun y => -f i y) x) :
    IsClarkeRegularAt (fun y => -⨅ i, f i y) x := fun v => by
  obtain ⟨i₀, hi₀⟩ := exists_eq_ciInf_of_finite (f := fun j => f j x)
  obtain ⟨i, hi, himax⟩ := Set.exists_max_image {i | f i x = ⨅ j, f j x}
    (fun i => clarkeDirDeriv (f i) x (-v)) (Set.toFinite _) ⟨i₀, hi₀⟩
  have hle : clarkeDirDeriv (fun y => -⨅ i, f i y) x v ≤
      clarkeDirDeriv (fun y => -f i y) x v := by
    rw [clarkeDirDeriv_neg hU (lipschitzOnWith_iInf hf), clarkeDirDeriv_neg hU (hf i)]
    exact clarkeDirDeriv_iInf_le hU hf fun j hj => himax j hj
  have hmin : LipschitzOnWith K (fun y => -⨅ i, f i y) U := (lipschitzOnWith_iInf hf).neg
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [((hreg i hi) v).eventually (lt_mem_nhds (ha.trans_le hle)),
      self_mem_nhdsWithin] with h h1 h2
    refine h1.trans_le (div_le_div_of_nonneg_right ?_ (le_of_lt h2))
    have := ciInf_le (Set.finite_range fun j => f j (x + h • v)).bddBelow i
    simp only [mem_ofPred_eq] at hi this ⊢
    linarith
  · exact (tendsto_const_nhds.prodMk tendsto_id).eventually
      (eventually_lt_of_clarkeDirDeriv_lt hU hmin ha)

end MaxMin

section CalculusGradient

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f g : E → ℝ} {x : E} {K K' : ℝ≥0}
  {U U' : Set E}

/-- **Sum rule for regular functions**: `∂(f + g)(x) = ∂f(x) + ∂g(x)`.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008), equation
(39). -/
@[blueprint "thm:isClarkeRegularAt-clarkeGradient-add"
  (title := "Sum rule for regular functions")
  (statement := /-- Let $E$ be finite-dimensional. If $f$ and $g$ are Lipschitz on neighborhoods of
    $x$ and regular at $x$ (\cref{def:isClarkeRegularAt}), then $\partial(f + g)(x) = \partial f(x)
    + \partial g(x)$ (\cref{def:clarkeGradient}).

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), equation (39). -/)
  (proof := /-- One inclusion is \cref{thm:clarkeGradient-add-subset}. For the other, $\langle a +
    b, v \rangle \le f^\circ(x; v) + g^\circ(x; v) = (f + g)^\circ(x; v)$
    (\cref{lem:isClarkeRegularAt-clarkeDirDeriv-fun-add}). -/)]
theorem IsClarkeRegularAt.clarkeGradient_add [FiniteDimensional ℝ E]
    (hf' : IsClarkeRegularAt f x) (hg' : IsClarkeRegularAt g x) (hU : U ∈ 𝓝 x)
    (hf : LipschitzOnWith K f U) (hU' : U' ∈ 𝓝 x) (hg : LipschitzOnWith K' g U') :
    clarkeGradient (fun y => f y + g y) x = clarkeGradient f x + clarkeGradient g x := by
  refine (clarkeGradient_add_subset hU hf hU' hg).antisymm ?_
  rintro _ ⟨a, ha, b, hb, rfl⟩ v
  rw [inner_add_left, hf'.clarkeDirDeriv_fun_add hg' hU hf hU' hg]
  exact add_le_add (ha v) (hb v)

/-- **Sum rule with nonnegative coefficients** for regular functions: `∂(s₁ f + s₂ g)(x) = s₁ •
∂f(x) + s₂ • ∂g(x)`.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008), equation
(39). -/
@[blueprint "thm:isClarkeRegularAt-clarkeGradient-const-mul-add-const-mul"
  (title := "Sum rule with nonnegative coefficients")
  (statement := /-- Let $E$ be finite-dimensional. If $f$ and $g$ are Lipschitz on neighborhoods of
    $x$ and regular at $x$, and $s_1, s_2 \ge 0$, then $\partial(s_1 f + s_2 g)(x) = s_1 \partial
    f(x) + s_2 \partial g(x)$ (\cref{def:clarkeGradient}).

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), equation (39). -/)
  (proof := /-- Nonnegative multiples of regular functions are regular
    (\cref{lem:isClarkeRegularAt-const-mul}). Combine
    \cref{thm:isClarkeRegularAt-clarkeGradient-add} with the dilation rule
    \cref{thm:clarkeGradient-const-mul}. -/)]
theorem IsClarkeRegularAt.clarkeGradient_const_mul_add_const_mul [FiniteDimensional ℝ E]
    (hf' : IsClarkeRegularAt f x) (hg' : IsClarkeRegularAt g x) (hU : U ∈ 𝓝 x)
    (hf : LipschitzOnWith K f U) (hU' : U' ∈ 𝓝 x) (hg : LipschitzOnWith K' g U') {s₁ s₂ : ℝ}
    (h₁ : 0 ≤ s₁) (h₂ : 0 ≤ s₂) :
    clarkeGradient (fun y => s₁ * f y + s₂ * g y) x =
      s₁ • clarkeGradient f x + s₂ • clarkeGradient g x := by
  rw [← clarkeGradient_const_mul hU hf, ← clarkeGradient_const_mul hU' hg]
  exact (hf'.const_mul h₁ hU hf).clarkeGradient_add (hg'.const_mul h₂ hU' hg) hU
    (lipschitzOnWith_const_mul s₁ hf) hU' (lipschitzOnWith_const_mul s₂ hg)

end CalculusGradient

section MaxMinGradient

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x : E} {K : ℝ≥0} {U : Set E}
  {ι : Type*} [Finite ι] [Nonempty ι] {f : ι → E → ℝ}

/-- **Generalized gradient of a finite maximum of regular functions**: if the functions active at
`x` are regular, `∂f_max(x)` is the closed convex hull of their generalized gradients.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
Proposition 7. -/
@[blueprint "thm:clarkeGradient-iSup-eq"
  (title := "Generalized gradient of a maximum of regular functions")
  (statement := /-- Let $E$ be finite-dimensional and $f_1, \dots, f_m$ be $K$-Lipschitz on a
    neighborhood of $x$. If $f_i$ is regular at $x$ for every $i \in I(x) = \{i : f_i(x) =
    f_{\max}(x)\}$, then \[ \partial f_{\max}(x) = \overline{\mathrm{co}} \bigcup_{i \in I(x)}
    \partial f_i(x) \] (\cref{def:clarkeGradient}).

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), Proposition 7. -/)
  (proof := /-- One inclusion is \cref{thm:clarkeGradient-iSup-subset}. For $i \in I(x)$, $\partial
    f_i(x) \subseteq \partial f_{\max}(x)$ by \cref{lem:clarkeDirDeriv-le-clarkeDirDeriv-iSup}, and
    $\partial f_{\max}(x)$ is closed and convex. -/)]
theorem clarkeGradient_iSup_eq [FiniteDimensional ℝ E] (hU : U ∈ 𝓝 x)
    (hf : ∀ i, LipschitzOnWith K (f i) U)
    (hreg : ∀ i, f i x = ⨆ j, f j x → IsClarkeRegularAt (f i) x) :
    clarkeGradient (fun y => ⨆ i, f i y) x =
      closedConvexHull ℝ (⋃ i ∈ {i | f i x = ⨆ j, f j x}, clarkeGradient (f i) x) := by
  refine (clarkeGradient_iSup_subset hU hf).antisymm (closedConvexHull_min ?_
    convex_clarkeGradient isClosed_clarkeGradient)
  refine iUnion₂_subset fun i hi ζ hζ v => (hζ v).trans ?_
  exact clarkeDirDeriv_le_clarkeDirDeriv_iSup hU hf hi (hreg i hi) v

/-- **Generalized gradient of a finite minimum**: if `-f i` is regular for the functions active at
`x`, `∂f_min(x)` is the closed convex hull of their generalized gradients.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
Proposition 7. -/
@[blueprint "thm:clarkeGradient-iInf-eq"
  (title := "Generalized gradient of a minimum")
  (statement := /-- Let $E$ be finite-dimensional and $f_1, \dots, f_m$ be $K$-Lipschitz on a
    neighborhood of $x$. If $-f_i$ is regular at $x$ for every $i \in I(x) = \{i : f_i(x) =
    f_{\min}(x)\}$, then \[ \partial f_{\min}(x) = \overline{\mathrm{co}} \bigcup_{i \in I(x)}
    \partial f_i(x) \] (\cref{def:clarkeGradient}).

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), Proposition 7. -/)
  (proof := /-- One inclusion is \cref{thm:clarkeGradient-iInf-subset}; the other follows from
    \cref{lem:clarkeDirDeriv-le-clarkeDirDeriv-iInf}. -/)]
theorem clarkeGradient_iInf_eq [FiniteDimensional ℝ E] (hU : U ∈ 𝓝 x)
    (hf : ∀ i, LipschitzOnWith K (f i) U)
    (hreg : ∀ i, f i x = ⨅ j, f j x → IsClarkeRegularAt (fun y => -f i y) x) :
    clarkeGradient (fun y => ⨅ i, f i y) x =
      closedConvexHull ℝ (⋃ i ∈ {i | f i x = ⨅ j, f j x}, clarkeGradient (f i) x) := by
  refine (clarkeGradient_iInf_subset hU hf).antisymm (closedConvexHull_min ?_
    convex_clarkeGradient isClosed_clarkeGradient)
  refine iUnion₂_subset fun i hi ζ hζ v => (hζ v).trans ?_
  exact clarkeDirDeriv_le_clarkeDirDeriv_iInf hU hf hi (hreg i hi) v

end MaxMinGradient
