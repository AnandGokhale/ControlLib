/-
Copyright (c) 2026 Francesco Bullo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Francesco Bullo
-/
module

public import ControlLib.Analysis.SetValued
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Architect

/-!
# The Clarke generalized gradient

For a function `f : E → ℝ` that is Lipschitz near `x`, Clarke's generalized directional
derivative is

  `clarkeDirDeriv f x v = limsup_{y → x, h → 0⁺} (f (y + h • v) - f y) / h`,

and the generalized gradient `clarkeGradient f x` is the set of vectors `ζ` with
`⟪ζ, v⟫ ≤ clarkeDirDeriv f x v` for every direction `v`.  It replaces the gradient for locally
Lipschitz functions that are not differentiable, such as `|x|` or a maximum of smooth functions.

## Main results

* `abs_clarkeDirDeriv_le`: if `f` is `K`-Lipschitz near `x`, then
  `|clarkeDirDeriv f x v| ≤ K * ‖v‖`.
* `convex_clarkeGradient`, `isClosed_clarkeGradient`, `clarkeGradient_subset_closedBall` and
  `isCompact_clarkeGradient`: the generalized gradient is convex and compact, inside the closed
  ball of radius the Lipschitz constant.
* `clarkeDirDeriv_add_le`, `clarkeDirDeriv_smul`: the generalized directional derivative is
  sublinear in the direction.
* `nonempty_clarkeGradient`: in finite dimensions the generalized gradient is nonempty.

## Implementation notes

The generalized gradient is defined from the generalized directional derivative, following
Clarke, rather than as the closed convex hull of limits of nearby gradients.  The two agree for
locally Lipschitz functions on finite-dimensional spaces, but the second needs Rademacher's
theorem and the independence of the excluded null set.  `clarkeDirDeriv` is a real `limsup`.  It
is meaningful when the difference quotients are bounded near `(x, 0)`, which holds when `f` is
Lipschitz near `x`, the standing hypothesis of every result here.
-/

@[expose] public section

open Set Filter Topology Metric
open scoped NNReal

variable {E : Type*}

section DirDeriv

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x : E} {K : ℝ≥0} {U : Set E}

/-- **Clarke's generalized directional derivative** of `f` at `x` in the direction `v`: the
`limsup` of the difference quotients `(f (y + h • v) - f y) / h` as `y → x` and `h → 0⁺`.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
generalized directional derivative. -/
@[blueprint "def:clarkeDirDeriv"
  (title := "Generalized directional derivative")
  (statement := /-- Let $E$ be a real normed space and $f : E \to \mathbb{R}$.  The
    \emph{generalized directional derivative} of $f$ at $x$ in the direction $v$ is
    \[ f^\circ(x; v) = \limsup_{y \to x,\ h \to 0^+} \frac{f(y + h v) - f(y)}{h} . \]

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), generalized directional derivative. -/)]
noncomputable def clarkeDirDeriv (f : E → ℝ) (x v : E) : ℝ :=
  limsup (fun p : E × ℝ => (f (p.1 + p.2 • v) - f p.1) / p.2) (𝓝 x ×ˢ 𝓝[>] 0)

/-- The difference quotients of a function that is `K`-Lipschitz near `x` are eventually bounded
by `K * ‖v‖` as `y → x` and `h → 0⁺`. -/
@[blueprint "lem:eventually-abs-sub-div-le-of-lipschitzOnWith"
  (title := "Bounded difference quotients")
  (latexEnv := "lemma")
  (statement := /-- If $f$ is $K$-Lipschitz on a neighborhood of $x$, then
    $|f(y + h v) - f(y)| / h \le K \|v\|$ for all $y$ near $x$ and all small $h > 0$. -/)
  (proof := /-- For $y$ near $x$ and small $h > 0$, both $y$ and $y + h v$ lie in the
    neighborhood, at distance $h \|v\|$. -/)]
lemma eventually_abs_sub_div_le_of_lipschitzOnWith (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U)
    (v : E) :
    ∀ᶠ p : E × ℝ in 𝓝 x ×ˢ 𝓝[>] 0, |(f (p.1 + p.2 • v) - f p.1) / p.2| ≤ K * ‖v‖ := by
  have hmove : Tendsto (fun p : E × ℝ => p.1 + p.2 • v) (𝓝 x ×ˢ 𝓝[>] 0) (𝓝 x) := by
    have h := (tendsto_fst (f := 𝓝 x) (g := 𝓝[>] (0 : ℝ))).add
      (((tendsto_snd (f := 𝓝 x) (g := 𝓝[>] (0 : ℝ))).mono_right nhdsWithin_le_nhds).smul_const v)
    simpa using h
  filter_upwards [tendsto_fst hU, hmove hU, tendsto_snd self_mem_nhdsWithin] with p hp1 hp2 hp3
  have hh : 0 < p.2 := hp3
  have hd := hf.dist_le_mul _ hp2 _ hp1
  rw [Real.dist_eq, dist_self_add_left, norm_smul, Real.norm_of_nonneg hh.le] at hd
  rw [abs_div, abs_of_pos hh, div_le_iff₀ hh]
  linarith

/-- If `f` is `K`-Lipschitz near `x`, the generalized directional derivative is bounded:
`|clarkeDirDeriv f x v| ≤ K * ‖v‖`. -/
@[blueprint "lem:abs-clarkeDirDeriv-le"
  (title := "Bound on the generalized directional derivative")
  (latexEnv := "lemma")
  (statement := /-- If $f$ is $K$-Lipschitz on a neighborhood of $x$, then
    $|f^\circ(x; v)| \le K \|v\|$ (\cref{def:clarkeDirDeriv}). -/)
  (proof := /-- The difference quotients lie eventually in $[-K\|v\|, K\|v\|]$
    (\cref{lem:eventually-abs-sub-div-le-of-lipschitzOnWith}), and so does their
    $\limsup$. -/)]
lemma abs_clarkeDirDeriv_le (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U) (v : E) :
    |clarkeDirDeriv f x v| ≤ K * ‖v‖ := by
  have hb := eventually_abs_sub_div_le_of_lipschitzOnWith hU hf v
  have hle : ∀ᶠ p : E × ℝ in 𝓝 x ×ˢ 𝓝[>] 0, (f (p.1 + p.2 • v) - f p.1) / p.2 ≤ K * ‖v‖ :=
    hb.mono fun _ hp => (le_abs_self _).trans hp
  have hge : ∀ᶠ p : E × ℝ in 𝓝 x ×ˢ 𝓝[>] 0, -(K * ‖v‖) ≤ (f (p.1 + p.2 • v) - f p.1) / p.2 :=
    hb.mono fun _ hp => neg_le_of_abs_le hp
  refine abs_le.2 ⟨?_, ?_⟩
  · refine le_limsup_of_le (isBoundedUnder_of_eventually_le hle) fun b hb' => ?_
    obtain ⟨p, hp1, hp2⟩ := (hge.and hb').exists
    exact hp1.trans hp2
  · exact limsup_le_of_le (isBoundedUnder_of_eventually_ge hge).isCoboundedUnder_le hle

/-- **Lower bounds on the generalized directional derivative.**  If `f` is Lipschitz near `x`, and
along some base points `y i → x` and step sizes `h i → 0⁺` the difference quotients are eventually
at least `c`, then `c ≤ clarkeDirDeriv f x v`. -/
@[blueprint "lem:le-clarkeDirDeriv-of-tendsto"
  (title := "Lower bounds on the generalized directional derivative")
  (latexEnv := "lemma")
  (statement := /-- Let $f$ be Lipschitz on a neighborhood of $x$.  If $y_i \to x$ and
    $h_i \to 0^+$ along a nontrivial filter, and eventually
    $c \le (f(y_i + h_i v) - f(y_i)) / h_i$, then $c \le f^\circ(x; v)$
    (\cref{def:clarkeDirDeriv}). -/)
  (proof := /-- The pairs $(y_i, h_i)$ tend to $(x, 0^+)$, so the quotients are frequently at least
    $c$ along the filter of the $\limsup$, which is bounded above
    (\cref{lem:eventually-abs-sub-div-le-of-lipschitzOnWith}). -/)]
lemma le_clarkeDirDeriv_of_tendsto {α : Type*} {l : Filter α} [l.NeBot] {y : α → E} {h : α → ℝ}
    {v : E} {c : ℝ} (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U) (hy : Tendsto y l (𝓝 x))
    (hh : Tendsto h l (𝓝[>] 0)) (hc : ∀ᶠ i in l, c ≤ (f (y i + h i • v) - f (y i)) / h i) :
    c ≤ clarkeDirDeriv f x v := by
  have hle : ∀ᶠ p : E × ℝ in 𝓝 x ×ˢ 𝓝[>] 0, (f (p.1 + p.2 • v) - f p.1) / p.2 ≤ K * ‖v‖ :=
    (eventually_abs_sub_div_le_of_lipschitzOnWith hU hf v).mono fun _ hp =>
      (le_abs_self _).trans hp
  exact le_limsup_of_frequently_le ((hy.prodMk hh).frequently hc.frequently)
    (isBoundedUnder_of_eventually_le hle)

/-- For a function strictly differentiable at `x`, the difference quotients
`(f (y + h • v) - f y) / h` converge to `f' v` as `y → x` and `h → 0⁺`. -/
@[blueprint "lem:hasStrictFDerivAt-tendsto-sub-div"
  (title := "Difference quotients of a strictly differentiable function")
  (latexEnv := "lemma")
  (statement := /-- If $f$ is strictly differentiable at $x$ with derivative $f'$, then
    $(f(y + h v) - f(y)) / h \to f'(v)$ as $y \to x$ and $h \to 0^+$. -/)
  (proof := /-- Strict differentiability bounds
    $|f(y + h v) - f(y) - h f'(v)|$ by $c\, h \|v\|$ for $(y + h v, y)$ near $(x, x)$, for every
    $c > 0$. -/)]
lemma HasStrictFDerivAt.tendsto_sub_div {f' : E →L[ℝ] ℝ} (hf : HasStrictFDerivAt f f' x) (v : E) :
    Tendsto (fun p : E × ℝ => (f (p.1 + p.2 • v) - f p.1) / p.2) (𝓝 x ×ˢ 𝓝[>] 0)
      (𝓝 (f' v)) := by
  have hlo := hasStrictFDerivAt_iff_isLittleO.1 hf
  have hmove : Tendsto (fun p : E × ℝ => p.1 + p.2 • v) (𝓝 x ×ˢ 𝓝[>] 0) (𝓝 x) := by
    have h := (tendsto_fst (f := 𝓝 x) (g := 𝓝[>] (0 : ℝ))).add
      (((tendsto_snd (f := 𝓝 x) (g := 𝓝[>] (0 : ℝ))).mono_right nhdsWithin_le_nhds).smul_const v)
    simpa using h
  have hmap : Tendsto (fun p : E × ℝ => (p.1 + p.2 • v, p.1)) (𝓝 x ×ˢ 𝓝[>] 0) (𝓝 (x, x)) :=
    hmove.prodMk_nhds tendsto_fst
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hc : 0 < ε / (‖v‖ + 1) := by positivity
  have hcv : ε / (‖v‖ + 1) * ‖v‖ < ε := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg v]
  filter_upwards [hmap.eventually (hlo.def hc), tendsto_snd self_mem_nhdsWithin] with p hp hh
  have hpos : 0 < p.2 := hh
  simp only [add_sub_cancel_left, map_smul, smul_eq_mul, norm_smul, Real.norm_eq_abs,
    abs_of_pos hpos] at hp
  have hq : (f (p.1 + p.2 • v) - f p.1) / p.2 - f' v =
      (f (p.1 + p.2 • v) - f p.1 - p.2 * f' v) / p.2 := by
    field_simp
  rw [Real.dist_eq, hq, abs_div, abs_of_pos hpos, div_lt_iff₀ hpos]
  calc |f (p.1 + p.2 • v) - f p.1 - p.2 * f' v| ≤ ε / (‖v‖ + 1) * (p.2 * ‖v‖) := hp
    _ = ε / (‖v‖ + 1) * ‖v‖ * p.2 := by ring
    _ < ε * p.2 := by gcongr

/-- For a function strictly differentiable at `x`, the generalized directional derivative is the
derivative: `clarkeDirDeriv f x v = f' v`. -/
@[blueprint "lem:clarkeDirDeriv-eq-of-hasStrictFDerivAt"
  (title := "Generalized directional derivative of a strictly differentiable function")
  (latexEnv := "lemma")
  (statement := /-- If $f$ is strictly differentiable at $x$ with derivative $f'$, then
    $f^\circ(x; v) = f'(v)$ (\cref{def:clarkeDirDeriv}). -/)
  (proof := /-- The difference quotients converge to $f'(v)$
    (\cref{lem:hasStrictFDerivAt-tendsto-sub-div}). -/)]
lemma clarkeDirDeriv_eq_of_hasStrictFDerivAt {f' : E →L[ℝ] ℝ} (hf : HasStrictFDerivAt f f' x)
    (v : E) : clarkeDirDeriv f x v = f' v :=
  (hf.tendsto_sub_div v).limsup_eq

/-- Subtracting a constant from `f` does not change its generalized directional derivative. -/
@[blueprint "lem:clarkeDirDeriv-sub-const"
  (title := "Generalized directional derivative of a shifted function")
  (latexEnv := "lemma")
  (statement := /-- For every constant $c \in \mathbb{R}$, the generalized directional derivative
    (\cref{def:clarkeDirDeriv}) of $y \mapsto f(y) - c$ equals that of $f$. -/)
  (proof := /-- The difference quotients of the two functions coincide. -/)]
lemma clarkeDirDeriv_sub_const (c : ℝ) (v : E) :
    clarkeDirDeriv (fun y => f y - c) x v = clarkeDirDeriv f x v := by
  simp only [clarkeDirDeriv, sub_sub_sub_cancel_right]

/-- **The generalized directional derivative is upper semicontinuous in the base point.**  If `f`
is Lipschitz near `x` and `clarkeDirDeriv f x v < c`, then `clarkeDirDeriv f y v ≤ c` for all `y`
near `x`. -/
@[blueprint "lem:eventually-clarkeDirDeriv-le"
  (title := "Upper semicontinuity of the generalized directional derivative")
  (latexEnv := "lemma")
  (statement := /-- If $f$ is Lipschitz on a neighborhood of $x$ and $f^\circ(x; v) < c$
    (\cref{def:clarkeDirDeriv}), then $f^\circ(y; v) \le c$ for all $y$ near $x$. -/)
  (proof := /-- The difference quotients at base points $y'$ near $x$ with small steps $h > 0$ are
    below $c$, since they are bounded (\cref{lem:eventually-abs-sub-div-le-of-lipschitzOnWith}).
    For $y$ in the interior of that neighborhood of $x$, every base point near $y$ is such a $y'$,
    so the $\limsup$ at $y$ is at most $c$. -/)]
lemma eventually_clarkeDirDeriv_le {v : E} {c : ℝ} (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U)
    (hc : clarkeDirDeriv f x v < c) : ∀ᶠ y in 𝓝 x, clarkeDirDeriv f y v ≤ c := by
  have hle : ∀ᶠ p : E × ℝ in 𝓝 x ×ˢ 𝓝[>] 0, (f (p.1 + p.2 • v) - f p.1) / p.2 ≤ K * ‖v‖ :=
    (eventually_abs_sub_div_le_of_lipschitzOnWith hU hf v).mono fun _ hp =>
      (le_abs_self _).trans hp
  obtain ⟨pa, hpa, pb, hpb, hp⟩ :=
    eventually_prod_iff.1 (eventually_lt_of_limsup_lt hc (isBoundedUnder_of_eventually_le hle))
  filter_upwards [eventually_eventually_nhds.2 hpa, eventually_mem_nhds_iff.2 hU] with y hy hyU
  have hge : ∀ᶠ p : E × ℝ in 𝓝 y ×ˢ 𝓝[>] 0, -(K * ‖v‖) ≤ (f (p.1 + p.2 • v) - f p.1) / p.2 :=
    (eventually_abs_sub_div_le_of_lipschitzOnWith hyU hf v).mono fun _ hp => neg_le_of_abs_le hp
  exact limsup_le_of_le (isBoundedUnder_of_eventually_ge hge).isCoboundedUnder_le
    ((hy.prod_mk hpb).mono fun p hp' => (hp hp'.1 hp'.2).le)

/-- An eventual upper bound on the difference quotients bounds the generalized directional
derivative. -/
@[blueprint "lem:clarkeDirDeriv-le-of-eventually-le"
  (title := "Upper bound on the generalized directional derivative")
  (latexEnv := "lemma")
  (statement := /-- Let $f$ be Lipschitz on a neighborhood of $x$.  If
    $(f(y + h v) - f(y)) / h \le c$ for all $y$ near $x$ and all small $h > 0$, then
    $f^\circ(x; v) \le c$ (\cref{def:clarkeDirDeriv}). -/)
  (proof := /-- The quotients are bounded below
    (\cref{lem:eventually-abs-sub-div-le-of-lipschitzOnWith}), so their $\limsup$ is at most
    $c$. -/)]
lemma clarkeDirDeriv_le_of_eventually_le {v : E} {c : ℝ} (hU : U ∈ 𝓝 x)
    (hf : LipschitzOnWith K f U)
    (h : ∀ᶠ p : E × ℝ in 𝓝 x ×ˢ 𝓝[>] 0, (f (p.1 + p.2 • v) - f p.1) / p.2 ≤ c) :
    clarkeDirDeriv f x v ≤ c := by
  have hge : ∀ᶠ p : E × ℝ in 𝓝 x ×ˢ 𝓝[>] 0, -(K * ‖v‖) ≤ (f (p.1 + p.2 • v) - f p.1) / p.2 :=
    (eventually_abs_sub_div_le_of_lipschitzOnWith hU hf v).mono fun _ hp => neg_le_of_abs_le hp
  exact limsup_le_of_le (isBoundedUnder_of_eventually_ge hge).isCoboundedUnder_le h

/-- Above the generalized directional derivative, the difference quotients are eventually
smaller. -/
@[blueprint "lem:eventually-lt-of-clarkeDirDeriv-lt"
  (title := "Difference quotients below a bound")
  (latexEnv := "lemma")
  (statement := /-- Let $f$ be Lipschitz on a neighborhood of $x$.  If $f^\circ(x; v) < c$
    (\cref{def:clarkeDirDeriv}), then $(f(y + h v) - f(y)) / h < c$ for all $y$ near $x$ and all
    small $h > 0$. -/)
  (proof := /-- The quotients are bounded above
    (\cref{lem:eventually-abs-sub-div-le-of-lipschitzOnWith}), so they are eventually below any
    number above their $\limsup$. -/)]
lemma eventually_lt_of_clarkeDirDeriv_lt {v : E} {c : ℝ} (hU : U ∈ 𝓝 x)
    (hf : LipschitzOnWith K f U) (hc : clarkeDirDeriv f x v < c) :
    ∀ᶠ p : E × ℝ in 𝓝 x ×ˢ 𝓝[>] 0, (f (p.1 + p.2 • v) - f p.1) / p.2 < c := by
  have hle : ∀ᶠ p : E × ℝ in 𝓝 x ×ˢ 𝓝[>] 0, (f (p.1 + p.2 • v) - f p.1) / p.2 ≤ K * ‖v‖ :=
    (eventually_abs_sub_div_le_of_lipschitzOnWith hU hf v).mono fun _ hp =>
      (le_abs_self _).trans hp
  exact eventually_lt_of_limsup_lt hc (isBoundedUnder_of_eventually_le hle)

/-- The generalized directional derivative vanishes in the zero direction. -/
@[blueprint "lem:clarkeDirDeriv-zero"
  (title := "Zero direction")
  (latexEnv := "lemma")
  (statement := /-- $f^\circ(x; 0) = 0$ (\cref{def:clarkeDirDeriv}). -/)
  (proof := /-- Every difference quotient in the direction $0$ vanishes. -/)]
lemma clarkeDirDeriv_zero : clarkeDirDeriv f x 0 = 0 := by
  simp [clarkeDirDeriv]

/-- **The generalized directional derivative is subadditive** in the direction.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
generalized directional derivative. -/
@[blueprint "lem:clarkeDirDeriv-add-le"
  (title := "Subadditivity of the generalized directional derivative")
  (latexEnv := "lemma")
  (statement := /-- If $f$ is Lipschitz on a neighborhood of $x$, then
    $f^\circ(x; v + w) \le f^\circ(x; v) + f^\circ(x; w)$ (\cref{def:clarkeDirDeriv}).

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), generalized directional derivative. -/)
  (proof := /-- Split the quotient in the direction $v + w$ as the quotient in the direction $v$
    at the base point $y + h w$ plus the quotient in the direction $w$ at $y$.  The base point
    $y + h w$ tends to $x$, so for $a > f^\circ(x; v)$ and $b > f^\circ(x; w)$ both parts are
    eventually below $a$ and $b$ (\cref{lem:eventually-lt-of-clarkeDirDeriv-lt}), and
    $f^\circ(x; v + w) \le a + b$ (\cref{lem:clarkeDirDeriv-le-of-eventually-le}). -/)]
lemma clarkeDirDeriv_add_le (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U) (v w : E) :
    clarkeDirDeriv f x (v + w) ≤ clarkeDirDeriv f x v + clarkeDirDeriv f x w := by
  refine le_of_forall_gt fun c hc => ?_
  obtain ⟨a, ha, b, hb, hab⟩ : ∃ a, clarkeDirDeriv f x v < a ∧ ∃ b, clarkeDirDeriv f x w < b ∧
      a + b < c := by
    refine ⟨clarkeDirDeriv f x v + (c - (clarkeDirDeriv f x v + clarkeDirDeriv f x w)) / 3,
      by linarith, clarkeDirDeriv f x w + (c - (clarkeDirDeriv f x v + clarkeDirDeriv f x w)) / 3,
      by linarith, by linarith⟩
  have hψ : Tendsto (fun p : E × ℝ => (p.1 + p.2 • w, p.2)) (𝓝 x ×ˢ 𝓝[>] 0)
      (𝓝 x ×ˢ 𝓝[>] 0) := by
    refine Tendsto.prodMk ?_ tendsto_snd
    have : Tendsto (fun p : E × ℝ => p.1 + p.2 • w) (𝓝 x ×ˢ 𝓝 0) (𝓝 (x + (0 : ℝ) • w)) := by
      rw [← nhds_prod_eq]
      exact (continuous_fst.add (continuous_snd.smul continuous_const)).tendsto _
    simpa using this.mono_left (prod_mono le_rfl nhdsWithin_le_nhds)
  refine (clarkeDirDeriv_le_of_eventually_le hU hf ?_).trans_lt hab
  filter_upwards [hψ.eventually (eventually_lt_of_clarkeDirDeriv_lt hU hf ha),
    eventually_lt_of_clarkeDirDeriv_lt hU hf hb] with p h1 h2
  have e : (f (p.1 + p.2 • (v + w)) - f p.1) / p.2 =
      (f (p.1 + p.2 • w + p.2 • v) - f (p.1 + p.2 • w)) / p.2 +
        (f (p.1 + p.2 • w) - f p.1) / p.2 := by
    rw [← add_div, smul_add, add_comm (p.2 • v) (p.2 • w), ← add_assoc]
    ring
  rw [e]
  exact (add_lt_add h1 h2).le

/-- Scaling the direction by `c > 0` scales the generalized directional derivative by at most
`c`. -/
@[blueprint "lem:clarkeDirDeriv-smul-le"
  (title := "Scaling the direction, upper bound")
  (latexEnv := "lemma")
  (statement := /-- If $f$ is Lipschitz on a neighborhood of $x$ and $c > 0$, then
    $f^\circ(x; c v) \le c f^\circ(x; v)$ (\cref{def:clarkeDirDeriv}). -/)
  (proof := /-- The quotient in the direction $c v$ with step $h$ is $c$ times the quotient in the
    direction $v$ with step $c h$, and $c h \to 0^+$.  For $a > f^\circ(x; v)$ it is eventually
    below $c a$ (\cref{lem:eventually-lt-of-clarkeDirDeriv-lt},
    \cref{lem:clarkeDirDeriv-le-of-eventually-le}). -/)]
lemma clarkeDirDeriv_smul_le {c : ℝ} (hc : 0 < c) (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U)
    (v : E) : clarkeDirDeriv f x (c • v) ≤ c * clarkeDirDeriv f x v := by
  refine le_of_forall_gt fun d hd => ?_
  have hd' : clarkeDirDeriv f x v < d / c := by rwa [lt_div_iff₀' hc]
  obtain ⟨a, ha, hadc⟩ := exists_between hd'
  have had : c * a < d := by
    rwa [lt_div_iff₀' hc] at hadc
  have hφ : Tendsto (fun p : E × ℝ => (p.1, c * p.2)) (𝓝 x ×ˢ 𝓝[>] 0) (𝓝 x ×ˢ 𝓝[>] 0) := by
    refine tendsto_fst.prodMk ?_
    have h1 : Tendsto (fun h : ℝ => c * h) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa using ((continuous_const_mul c).tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with h hh
        exact mul_pos hc hh
    exact h1.comp tendsto_snd
  refine (clarkeDirDeriv_le_of_eventually_le hU hf ?_).trans_lt had
  filter_upwards [hφ.eventually (eventually_lt_of_clarkeDirDeriv_lt hU hf ha),
    tendsto_snd.eventually (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)] with p h1 h2
  have hp : (0 : ℝ) < p.2 := h2
  have e : (f (p.1 + p.2 • c • v) - f p.1) / p.2 =
      c * ((f (p.1 + (c * p.2) • v) - f p.1) / (c * p.2)) := by
    rw [smul_smul, mul_comm p.2 c]
    field_simp
  rw [e]
  exact (mul_lt_mul_of_pos_left h1 hc).le

/-- **The generalized directional derivative is positively homogeneous** in the direction.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
generalized directional derivative. -/
@[blueprint "lem:clarkeDirDeriv-smul"
  (title := "Positive homogeneity of the generalized directional derivative")
  (latexEnv := "lemma")
  (statement := /-- If $f$ is Lipschitz on a neighborhood of $x$ and $c > 0$, then
    $f^\circ(x; c v) = c f^\circ(x; v)$ (\cref{def:clarkeDirDeriv}).

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), generalized directional derivative. -/)
  (proof := /-- Apply \cref{lem:clarkeDirDeriv-smul-le} to $c$ and to $c^{-1}$. -/)]
lemma clarkeDirDeriv_smul {c : ℝ} (hc : 0 < c) (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U)
    (v : E) : clarkeDirDeriv f x (c • v) = c * clarkeDirDeriv f x v := by
  refine le_antisymm (clarkeDirDeriv_smul_le hc hU hf v) ?_
  have := clarkeDirDeriv_smul_le (inv_pos.2 hc) hU hf (c • v)
  rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at this
  rwa [← le_div_iff₀' hc, div_eq_inv_mul]

end DirDeriv

section Gradient

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E → ℝ} {x : E} {K : ℝ≥0}
  {U : Set E}

/-- The **Clarke generalized gradient** of `f` at `x`: the vectors `ζ` with
`⟪ζ, v⟫ ≤ clarkeDirDeriv f x v` for every direction `v`.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
generalized gradient. -/
@[blueprint "def:clarkeGradient"
  (title := "Generalized gradient")
  (statement := /-- Let $E$ be a real inner product space and $f : E \to \mathbb{R}$.  The
    \emph{generalized gradient} of $f$ at $x$ is
    \[ \partial f(x) = \{\zeta \in E : \langle \zeta, v \rangle \le f^\circ(x; v)
       \text{ for all } v \in E\}, \]
    with $f^\circ$ the generalized directional derivative (\cref{def:clarkeDirDeriv}).

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), generalized gradient. -/)]
def clarkeGradient (f : E → ℝ) (x : E) : Set E :=
  {ζ | ∀ v, inner ℝ ζ v ≤ clarkeDirDeriv f x v}

/-- Membership in the generalized gradient. -/
@[blueprint "lem:mem-clarkeGradient-iff"
  (title := "Membership in the generalized gradient")
  (latexEnv := "lemma")
  (statement := /-- $\zeta \in \partial f(x)$ (\cref{def:clarkeGradient}) if and only if
    $\langle \zeta, v \rangle \le f^\circ(x; v)$ for every $v$. -/)
  (proof := /-- This is the definition. -/)]
lemma mem_clarkeGradient_iff {ζ : E} :
    ζ ∈ clarkeGradient f x ↔ ∀ v, inner ℝ ζ v ≤ clarkeDirDeriv f x v :=
  Iff.rfl

/-- The generalized gradient is convex.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
Proposition 6. -/
@[blueprint "lem:convex-clarkeGradient"
  (title := "The generalized gradient is convex")
  (latexEnv := "lemma")
  (statement := /-- $\partial f(x)$ (\cref{def:clarkeGradient}) is convex.

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), Proposition 6. -/)
  (proof := /-- It is an intersection of half-spaces. -/)]
lemma convex_clarkeGradient : Convex ℝ (clarkeGradient f x) := by
  intro a ha b hb s t hs ht hst v
  rw [inner_add_left, inner_smul_left, inner_smul_left]
  simp only [RCLike.conj_to_real]
  calc s * inner ℝ a v + t * inner ℝ b v
      ≤ s * clarkeDirDeriv f x v + t * clarkeDirDeriv f x v := by
        gcongr
        · exact ha v
        · exact hb v
    _ = clarkeDirDeriv f x v := by rw [← add_mul, hst, one_mul]

/-- The generalized gradient is closed. -/
@[blueprint "lem:isClosed-clarkeGradient"
  (title := "The generalized gradient is closed")
  (latexEnv := "lemma")
  (statement := /-- $\partial f(x)$ (\cref{def:clarkeGradient}) is closed. -/)
  (proof := /-- It is an intersection of closed half-spaces. -/)]
lemma isClosed_clarkeGradient : IsClosed (clarkeGradient f x) := by
  simp only [clarkeGradient, ofPred_forall]
  exact isClosed_iInter fun v => isClosed_le (continuous_id.inner continuous_const)
    continuous_const

/-- If `f` is `K`-Lipschitz near `x`, its generalized gradient at `x` lies in the closed ball of
radius `K`. -/
@[blueprint "lem:clarkeGradient-subset-closedBall"
  (title := "Bound on the generalized gradient")
  (latexEnv := "lemma")
  (statement := /-- If $f$ is $K$-Lipschitz on a neighborhood of $x$, then
    $\partial f(x) \subseteq \bar B(0, K)$ (\cref{def:clarkeGradient}). -/)
  (proof := /-- For $\zeta \in \partial f(x)$, take $v = \zeta$:
    $\|\zeta\|^2 \le f^\circ(x; \zeta) \le K \|\zeta\|$ (\cref{lem:abs-clarkeDirDeriv-le}). -/)]
lemma clarkeGradient_subset_closedBall (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U) :
    clarkeGradient f x ⊆ closedBall 0 K := by
  intro ζ hζ
  rw [mem_closedBall_zero_iff]
  have h1 : ‖ζ‖ ^ 2 ≤ K * ‖ζ‖ := by
    rw [← real_inner_self_eq_norm_sq]
    exact (hζ ζ).trans ((le_abs_self _).trans (abs_clarkeDirDeriv_le hU hf ζ))
  rcases (norm_nonneg ζ).eq_or_lt with h | h
  · rw [← h]
    exact K.coe_nonneg
  · nlinarith

/-- If `f` is Lipschitz near `x` and `E` is finite-dimensional, the generalized gradient at `x` is
compact.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
Proposition 6. -/
@[blueprint "lem:isCompact-clarkeGradient"
  (title := "The generalized gradient is compact")
  (latexEnv := "lemma")
  (statement := /-- Let $E$ be finite-dimensional.  If $f$ is Lipschitz on a neighborhood of $x$,
    then $\partial f(x)$ (\cref{def:clarkeGradient}) is compact.

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), Proposition 6. -/)
  (proof := /-- It is closed (\cref{lem:isClosed-clarkeGradient}) and bounded
    (\cref{lem:clarkeGradient-subset-closedBall}). -/)]
lemma isCompact_clarkeGradient [FiniteDimensional ℝ E] (hU : U ∈ 𝓝 x)
    (hf : LipschitzOnWith K f U) : IsCompact (clarkeGradient f x) :=
  (isCompact_closedBall 0 K).of_isClosed_subset isClosed_clarkeGradient
    (clarkeGradient_subset_closedBall hU hf)

/-- **The generalized gradient is nonempty.**

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
Proposition 6. -/
@[blueprint "thm:nonempty-clarkeGradient"
  (title := "The generalized gradient is nonempty")
  (statement := /-- Let $E$ be finite-dimensional.  If $f$ is Lipschitz on a neighborhood of $x$,
    then $\partial f(x)$ (\cref{def:clarkeGradient}) is nonempty.

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), Proposition 6. -/)
  (proof := /-- The map $v \mapsto f^\circ(x; v)$ is positively homogeneous and subadditive
    (\cref{lem:clarkeDirDeriv-smul}, \cref{lem:clarkeDirDeriv-add-le}).  By the Hahn--Banach
    theorem there is a linear functional $\ell \le f^\circ(x; \cdot)$.  It is continuous since $E$
    is finite-dimensional, and the vector that represents it is in $\partial f(x)$. -/)]
theorem nonempty_clarkeGradient [FiniteDimensional ℝ E] (hU : U ∈ 𝓝 x)
    (hf : LipschitzOnWith K f U) : (clarkeGradient f x).Nonempty := by
  obtain ⟨ℓ, -, hℓ⟩ := exists_extension_of_le_sublinear ⟨⊥, 0⟩ (clarkeDirDeriv f x)
    (fun c hc v => clarkeDirDeriv_smul hc hU hf v) (clarkeDirDeriv_add_le hU hf)
    (fun v => by
      obtain ⟨v, hv⟩ := v
      rw [Submodule.mem_bot] at hv
      subst hv
      simp [clarkeDirDeriv_zero])
  refine ⟨(InnerProductSpace.toDual ℝ E).symm (LinearMap.toContinuousLinearMap ℓ), fun v => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  exact hℓ v

/-- **The generalized gradient of a strictly differentiable function** is the gradient: the vector
that represents the derivative through the inner product.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
Proposition 6. -/
@[blueprint "thm:clarkeGradient-eq-singleton-of-hasStrictFDerivAt"
  (title := "Generalized gradient of a strictly differentiable function")
  (statement := /-- Let $E$ be a real Hilbert space.  If $f$ is strictly differentiable at $x$
    (in particular, if $f$ is continuously differentiable near $x$), then
    $\partial f(x) = \{\nabla f(x)\}$ (\cref{def:clarkeGradient}), with $\nabla f(x)$ the vector
    representing the derivative.

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), Proposition 6. -/)
  (proof := /-- By \cref{lem:clarkeDirDeriv-eq-of-hasStrictFDerivAt}, $\zeta \in \partial f(x)$
    if and only if $\langle \zeta, v \rangle \le f'(v)$ for every $v$, and applying this to
    $-v$ gives equality. -/)]
theorem clarkeGradient_eq_singleton_of_hasStrictFDerivAt [CompleteSpace E] {f' : E →L[ℝ] ℝ}
    (hf : HasStrictFDerivAt f f' x) :
    clarkeGradient f x = {(InnerProductSpace.toDual ℝ E).symm f'} := by
  ext ζ
  simp only [mem_clarkeGradient_iff, clarkeDirDeriv_eq_of_hasStrictFDerivAt hf,
    mem_singleton_iff]
  constructor
  · intro h
    rw [LinearIsometryEquiv.eq_symm_apply]
    ext v
    rw [InnerProductSpace.toDual_apply_apply]
    have h2 := h (-v)
    rw [inner_neg_right, map_neg] at h2
    linarith [h v]
  · rintro rfl v
    rw [InnerProductSpace.toDual_symm_apply]

/-- A point is **critical** for `f`, in the sense of Clarke, when `0` lies in the generalized
gradient of `f` there.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
critical points. -/
@[blueprint "def:isClarkeCritical"
  (title := "Critical point")
  (statement := /-- A point $x$ is a \emph{critical point} of $f$ when
    $0 \in \partial f(x)$ (\cref{def:clarkeGradient}).

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), critical points. -/)]
def IsClarkeCritical (f : E → ℝ) (x : E) : Prop :=
  0 ∈ clarkeGradient f x

/-- **Local minimizers are critical**: if `f` is Lipschitz near a local minimizer `x`, then `0` lies
in the generalized gradient of `f` at `x`.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
critical points. -/
@[blueprint "lem:isLocalMin-isClarkeCritical"
  (title := "Local minimizers are critical")
  (latexEnv := "lemma")
  (statement := /-- If $f$ is Lipschitz on a neighborhood of a local minimizer $x$, then $x$ is a
    critical point of $f$ (\cref{def:isClarkeCritical}).

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), critical points. -/)
  (proof := /-- With base point $y = x$, the quotients $(f(x + h v) - f(x)) / h$ are nonnegative
    for small $h > 0$, so $f^\circ(x; v) \ge 0 = \langle 0, v \rangle$
    (\cref{lem:le-clarkeDirDeriv-of-tendsto}). -/)]
lemma IsLocalMin.isClarkeCritical (hmin : IsLocalMin f x) (hU : U ∈ 𝓝 x)
    (hf : LipschitzOnWith K f U) : IsClarkeCritical f x := by
  intro v
  rw [inner_zero_left]
  have hmove : Tendsto (fun h : ℝ => x + h • v) (𝓝[>] 0) (𝓝 x) := by
    have h := ((tendsto_id (x := 𝓝[>] (0 : ℝ))).mono_right nhdsWithin_le_nhds).smul_const v
    simpa using tendsto_const_nhds.add h
  refine le_clarkeDirDeriv_of_tendsto hU hf tendsto_const_nhds tendsto_id ?_
  filter_upwards [hmove.eventually hmin, self_mem_nhdsWithin] with h hh1 hh2
  exact div_nonneg (sub_nonneg.2 hh1) (le_of_lt hh2)

/-- **Local maximizers are critical**: if `f` is Lipschitz near a local maximizer `x`, then `0` lies
in the generalized gradient of `f` at `x`.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
critical points. -/
@[blueprint "lem:isLocalMax-isClarkeCritical"
  (title := "Local maximizers are critical")
  (latexEnv := "lemma")
  (statement := /-- If $f$ is Lipschitz on a neighborhood of a local maximizer $x$, then $x$ is a
    critical point of $f$ (\cref{def:isClarkeCritical}).

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), critical points. -/)
  (proof := /-- With base points $y = x - h v$, the quotients $(f(x) - f(x - h v)) / h$ are
    nonnegative for small $h > 0$, so $f^\circ(x; v) \ge 0$
    (\cref{lem:le-clarkeDirDeriv-of-tendsto}). -/)]
lemma IsLocalMax.isClarkeCritical (hmax : IsLocalMax f x) (hU : U ∈ 𝓝 x)
    (hf : LipschitzOnWith K f U) : IsClarkeCritical f x := by
  intro v
  rw [inner_zero_left]
  have hmove : Tendsto (fun h : ℝ => x - h • v) (𝓝[>] 0) (𝓝 x) := by
    have h := ((tendsto_id (x := 𝓝[>] (0 : ℝ))).mono_right nhdsWithin_le_nhds).smul_const v
    simpa using tendsto_const_nhds.sub h
  refine le_clarkeDirDeriv_of_tendsto hU hf hmove tendsto_id ?_
  filter_upwards [hmove.eventually hmax, self_mem_nhdsWithin] with h hh1 hh2
  rw [id, sub_add_cancel]
  exact div_nonneg (sub_nonneg.2 hh1) (le_of_lt hh2)

/-- Subtracting a constant from `f` does not change its generalized gradient. -/
@[blueprint "lem:clarkeGradient-sub-const"
  (title := "Generalized gradient of a shifted function")
  (latexEnv := "lemma")
  (statement := /-- For every constant $c \in \mathbb{R}$, the generalized gradient
    (\cref{def:clarkeGradient}) of $y \mapsto f(y) - c$ equals that of $f$. -/)
  (proof := /-- The generalized directional derivatives coincide
    (\cref{lem:clarkeDirDeriv-sub-const}). -/)]
lemma clarkeGradient_sub_const (c : ℝ) :
    clarkeGradient (fun y => f y - c) x = clarkeGradient f x := by
  simp only [clarkeGradient, clarkeDirDeriv_sub_const]

/-- **The generalized gradient is upper semicontinuous.**  If `E` is finite-dimensional and `f` is
Lipschitz near `x`, then `y ↦ ∂f(y)` is upper hemicontinuous at `x`.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
Proposition 6. -/
@[blueprint "thm:upperHemicontinuousAt-clarkeGradient"
  (title := "The generalized gradient is upper semicontinuous")
  (statement := /-- Let $E$ be a finite-dimensional real inner product space.  If $f$ is Lipschitz
    on a neighborhood of $x$, then $y \mapsto \partial f(y)$ (\cref{def:clarkeGradient}) is upper
    hemicontinuous at $x$.

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), Proposition 6. -/)
  (proof := /-- Let $W$ be open with $\partial f(x) \subseteq W$, and let $K$ be a Lipschitz
    constant near $x$, so that $\partial f(y) \subseteq \bar B(0, K)$ for $y$ near $x$
    (\cref{lem:clarkeGradient-subset-closedBall}).  Every $\zeta$ in the compact set
    $\bar B(0, K) \setminus W$ lies outside $\partial f(x)$, so
    $f^\circ(x; v) < c < \langle \zeta, v \rangle$ for some $v$ and $c$.  Then
    $f^\circ(y; v) \le c$ for $y$ near $x$ (\cref{lem:eventually-clarkeDirDeriv-le}) and
    $\langle \zeta', v \rangle > c$ for $\zeta'$ near $\zeta$, so $\zeta' \notin \partial f(y)$.
    Compactness makes the neighborhood of $x$ uniform in $\zeta$, and then
    $\partial f(y) \subseteq W$. -/)]
theorem upperHemicontinuousAt_clarkeGradient [FiniteDimensional ℝ E] {U : Set E}
    (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U) : UpperHemicontinuousAt (clarkeGradient f) x := by
  rw [upperHemicontinuousAt_iff_forall_isOpen]
  intro W hW hxW
  have hC : IsCompact (closedBall (0 : E) K \ W) := (isCompact_closedBall 0 K).diff hW
  have hball : ∀ᶠ y in 𝓝 x, clarkeGradient f y ⊆ closedBall 0 K :=
    (eventually_mem_nhds_iff.2 hU).mono fun y hy => clarkeGradient_subset_closedBall hy hf
  have hout : ∀ᶠ y in 𝓝 x, ∀ ζ ∈ closedBall (0 : E) K \ W, ζ ∉ clarkeGradient f y := by
    refine hC.eventually_forall_of_forall_eventually fun ζ hζ => ?_
    have hζx : ζ ∉ clarkeGradient f x := fun h => hζ.2 (hxW h)
    rw [mem_clarkeGradient_iff, not_forall] at hζx
    obtain ⟨v, hv⟩ := hζx
    obtain ⟨c, hc1, hc2⟩ := exists_between (not_le.1 hv)
    have h2 : ∀ᶠ ζ' in 𝓝 ζ, c < inner ℝ ζ' v :=
      (continuous_id.inner continuous_const).continuousAt.eventually (lt_mem_nhds hc2)
    rw [nhds_prod_eq]
    filter_upwards [(eventually_clarkeDirDeriv_le hU hf hc1).prod_mk h2] with p hp hpζ
    exact lt_irrefl c (hp.2.trans_le ((hpζ v).trans hp.1))
  filter_upwards [hball, hout] with y hy1 hy2 ζ hζ
  by_contra hζW
  exact hy2 ζ ⟨hy1 hζ, hζW⟩ hζ

/-- **The generalized gradient is locally bounded.**  If `f` is locally Lipschitz, then
`y ↦ ∂f(y)` is locally bounded.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
Proposition 6. -/
@[blueprint "lem:isLocallyBounded-clarkeGradient"
  (title := "The generalized gradient is locally bounded")
  (latexEnv := "lemma")
  (statement := /-- If $f$ is locally Lipschitz, then $y \mapsto \partial f(y)$
    (\cref{def:clarkeGradient}) is locally bounded (\cref{def:isLocallyBounded}).

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), Proposition 6. -/)
  (proof := /-- If $f$ is $K$-Lipschitz on a neighborhood $U$ of $x$, then
    $\partial f(y) \subseteq \bar B(0, K)$ for $y$ in the interior of $U$
    (\cref{lem:clarkeGradient-subset-closedBall}). -/)]
lemma isLocallyBounded_clarkeGradient (hf : LocallyLipschitz f) :
    IsLocallyBounded (clarkeGradient f) := by
  intro x
  obtain ⟨K, t, ht, hft⟩ := hf x
  refine ⟨interior t, interior_mem_nhds.2 ht,
    (isBounded_closedBall (x := (0 : E)) (r := K)).subset ?_⟩
  exact iUnion₂_subset fun y hy =>
    clarkeGradient_subset_closedBall (mem_interior_iff_mem_nhds.1 hy) hft

/-- **The critical set is closed.**  If `E` is finite-dimensional and `f` is locally Lipschitz,
the set of critical points of `f` is closed. -/
@[blueprint "lem:isClosed-setOf-isClarkeCritical"
  (title := "The critical set is closed")
  (latexEnv := "lemma")
  (statement := /-- Let $E$ be a finite-dimensional real inner product space.  If $f$ is locally
    Lipschitz, the set of critical points of $f$ (\cref{def:isClarkeCritical}) is closed. -/)
  (proof := /-- If $0 \notin \partial f(x)$, then $\partial f(x)$ lies in the open set
    $E \setminus \{0\}$, and so does $\partial f(y)$ for $y$ near $x$
    (\cref{thm:upperHemicontinuousAt-clarkeGradient}). -/)]
lemma isClosed_setOf_isClarkeCritical [FiniteDimensional ℝ E] (hf : LocallyLipschitz f) :
    IsClosed {y | IsClarkeCritical f y} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨K, t, ht, hft⟩ := hf x
  filter_upwards [(upperHemicontinuousAt_iff_forall_isOpen.1
    (upperHemicontinuousAt_clarkeGradient ht hft)) {0}ᶜ isOpen_compl_singleton
    fun ζ hζ h0 => hx (by rw [mem_singleton_iff.1 h0] at hζ; exact hζ)] with y hy h0
  exact hy h0 rfl

end Gradient
