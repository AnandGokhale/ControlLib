/-
Copyright (c) 2026 Francesco Bullo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Francesco Bullo
-/
module

public import ControlLib.Stability.Inclusion.LyapunovFunctions
public import ControlLib.Stability.Inclusion.LaSalle
public import ControlLib.Analysis.Continuity
public import Architect

/-!
# `Stability.Inclusion.LyapunovTheorems` — the nonsmooth Lyapunov theorem

A nonsmooth Lyapunov function (`IsNonsmoothLyapunovFunctionOn`) for an equilibrium of a
differential inclusion on a finite-dimensional inner product space makes the equilibrium strongly
stable: every solution starting near the equilibrium stays near it.

## Main results

* `IsNonsmoothLyapunovFunctionOn.stronglyStable`: the stability part of the nonsmooth Lyapunov
  theorem.
-/

@[expose] public section

open Set Filter Topology Metric

namespace DifferentialInclusion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] {S : DifferentialInclusion E} {f : E → ℝ} {D : Set E} {x_eq : E}

/-- **Nonsmooth Lyapunov theorem, stability.**  An equilibrium with a nonsmooth Lyapunov function
is strongly stable.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
Theorem 1. -/
@[blueprint "thm:differentialInclusion-isNonsmoothLyapunovFunctionOn-stronglyStable"
  (title := "Nonsmooth Lyapunov theorem, stability")
  (statement := /-- Let $E$ be a finite-dimensional real inner product space.  If $f$ is a
    nonsmooth Lyapunov function for $x_{\mathrm{eq}}$ on $D$
    (\cref{def:differentialInclusion-isNonsmoothLyapunovFunctionOn}), then $x_{\mathrm{eq}}$ is
    strongly stable (\cref{def:differentialInclusion-stronglyStable}).

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), Theorem 1. -/)
  (proof := /-- Given $\varepsilon > 0$, choose $0 < r < \varepsilon$ with
    $\bar B(x_{\mathrm{eq}}, r) \subseteq D$.  The sphere of radius $r$ is compact and $f$ is
    continuous and positive on it, so $f \ge m$ there for some $m > 0$.  By continuity choose
    $\delta \le r$ with $f < m$ on $B(x_{\mathrm{eq}}, \delta)$.  If a solution starting in that
    ball reached distance $\varepsilon$, it would first meet the sphere at a time $\tau$
    (\cref{thm:exists-first-sphere-hit}) while staying in $\bar B(x_{\mathrm{eq}}, r)$ before,
    and $f \circ x$ is nonincreasing on $[0, \tau]$
    (\cref{lem:differentialInclusion-isSolutionOn-antitoneOn-comp}), so
    $m \le f(x(\tau)) \le f(x(0)) < m$. -/)]
theorem IsNonsmoothLyapunovFunctionOn.stronglyStable
    (hV : S.IsNonsmoothLyapunovFunctionOn f D x_eq) : S.StronglyStable x_eq := by
  intro ε hε
  -- a closed ball of radius `r < ε` inside `D`
  obtain ⟨ρ, hρ, hρD⟩ := Metric.isOpen_iff.1 hV.isOpen x_eq hV.mem
  set r := min (ρ / 2) (ε / 2) with hr_def
  have hr : 0 < r := lt_min (half_pos hρ) (half_pos hε)
  have hrε : r < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  have hrD : closedBall x_eq r ⊆ D :=
    (closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hρ))).trans hρD
  have hcont : ContinuousOn f D := hV.locallyLipschitzOn.continuousOn
  -- a positive lower bound `m` of `f` on the sphere of radius `r`
  have hsphD : sphere x_eq r ⊆ D := sphere_subset_closedBall.trans hrD
  obtain ⟨m, hm, hmf⟩ : ∃ m > (0 : ℝ), ∀ y ∈ sphere x_eq r, m ≤ f y := by
    rcases (sphere x_eq r).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, by simp [he]⟩
    obtain ⟨y₀, hy₀, hmin⟩ := (isCompact_sphere x_eq r).exists_isMinOn hne (hcont.mono hsphD)
    have hne₀ : y₀ ≠ x_eq := by
      intro h
      rw [h, mem_sphere, dist_self] at hy₀
      exact hr.ne hy₀
    exact ⟨f y₀, hV.pos y₀ (hsphD hy₀) hne₀, fun y hy => hmin hy⟩
  -- `f < m` near `x_eq`
  obtain ⟨δ', hδ', hδ'f⟩ := Metric.continuousAt_iff.1
    (hcont.continuousAt (hV.isOpen.mem_nhds hV.mem)) m hm
  refine ⟨min δ' r, lt_min hδ' hr, fun T x hx hx0 t ht => ?_⟩
  by_contra hfar
  rw [not_lt] at hfar
  obtain ⟨τ, hτ, hτr, hbefore⟩ := exists_first_sphere_hit (hx.continuousOn ordConnected_Icc)
    (hx0.trans_le (min_le_right _ _)) ht (hrε.le.trans hfar)
  have hmaps : MapsTo x (Icc 0 τ) D := fun s hs =>
    hrD (by rw [mem_closedBall, dist_eq_norm]; exact hbefore s hs)
  have hanti := (hx.mono (Icc_subset_Icc le_rfl hτ.2)).antitoneOn_comp hV.isOpen
    hV.locallyLipschitzOn hV.isClarkeRegularAt hmaps fun s hs => hV.lie_nonpos _ (hmaps hs)
  have h1 : f (x τ) ≤ f (x 0) := hanti ⟨le_rfl, hτ.1⟩ ⟨hτ.1, le_rfl⟩ hτ.1
  have h2 : f (x 0) < m := by
    have h := hδ'f (by rw [dist_eq_norm]; exact hx0.trans_le (min_le_left _ _))
    rw [hV.apply_eq_zero, Real.dist_eq, sub_zero] at h
    exact (abs_lt.1 h).2
  have h3 : m ≤ f (x τ) := hmf _ (by rw [mem_sphere, dist_eq_norm]; exact hτr)
  linarith

/-- **Nonsmooth Lyapunov theorem, asymptotic stability.**  An equilibrium with a strict nonsmooth
Lyapunov function on `D` is strongly asymptotically stable, provided `F` is locally bounded and,
on `D`, upper semicontinuous with closed convex values.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
Theorem 1. -/
@[blueprint "thm:differentialInclusion-strictNonsmoothLyapunov-stronglyAsymptoticallyStable"
  (title := "Nonsmooth Lyapunov theorem, asymptotic stability")
  (statement := /-- Let $E$ be a finite-dimensional real inner product space, $F$ locally
    bounded (\cref{def:isLocallyBounded}) and, at every point $y \in D$, upper hemicontinuous with
    $F(y)$ closed and convex.  If $f$ is a strict nonsmooth Lyapunov function for
    $x_{\mathrm{eq}}$ on $D$ (\cref{def:differentialInclusion-isStrictNonsmoothLyapunovFunctionOn}),
    then $x_{\mathrm{eq}}$ is strongly asymptotically stable
    (\cref{def:differentialInclusion-stronglyAsymptoticallyStable}).

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), Theorem 1. -/)
  (proof := /-- Strong stability is
    \cref{thm:differentialInclusion-isNonsmoothLyapunovFunctionOn-stronglyStable}.  Choose $r > 0$
    with $K = \bar B(x_{\mathrm{eq}}, r) \subseteq D$, and $\delta$ such that solutions starting
    within $\delta$ stay within $r$.  Such a solution on $[0, \infty)$ stays in the compact $K$,
    on which the velocities are bounded, so its $\omega$-limit set lies in the closure of
    $K \cap \{y : 0 \in \widetilde{\mathcal{L}}_F f(y)\}$
    (\cref{lem:differentialInclusion-isSolutionOn-omegaLimitSet-subset-closure}).  The strict
    decrease makes that set $\{x_{\mathrm{eq}}\}$ or empty, so the solution converges to
    $x_{\mathrm{eq}}$ (\cref{lem:tendsto-nhdsSet-of-omegaLimitSet-subset}). -/)]
theorem IsStrictNonsmoothLyapunovFunctionOn.stronglyAsymptoticallyStable
    (hV : S.IsStrictNonsmoothLyapunovFunctionOn f D x_eq) (hbdd : IsLocallyBounded S.F)
    (husc : ∀ y ∈ D, UpperHemicontinuousAt S.F y) (hconv : ∀ y ∈ D, Convex ℝ (S.F y))
    (hclosed : ∀ y ∈ D, IsClosed (S.F y)) : S.StronglyAsymptoticallyStable x_eq := by
  refine ⟨hV.stronglyStable, ?_⟩
  -- a compact ball `K` inside `D`
  obtain ⟨ρ, hρ, hρD⟩ := Metric.isOpen_iff.1 hV.isOpen x_eq hV.mem
  set K := closedBall x_eq (ρ / 2) with hK_def
  have hKD : K ⊆ D := (closedBall_subset_ball (half_lt_self hρ)).trans hρD
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨δ, hδ, hstay⟩ := hV.stronglyStable (ρ / 2) (half_pos hρ)
  obtain ⟨C, hC⟩ := (hbdd.isBounded_biUnion_of_isCompact hK).exists_norm_le
  refine ⟨δ, hδ, fun x hx hx0 => ?_⟩
  have hxK : ∀ t, 0 ≤ t → x t ∈ K := fun t ht => by
    rw [hK_def, mem_closedBall, dist_eq_norm]
    exact (hstay t x (hx.mono Icc_subset_Ici_self) hx0 t ⟨ht, le_rfl⟩).le
  have hM : ∀ y ∈ K, ∀ w ∈ S.F y, ‖w‖ ≤ (Real.toNNReal C : ℝ) := fun y hy w hw =>
    (hC w (mem_iUnion₂.2 ⟨y, hy, hw⟩)).trans (Real.le_coe_toNNReal C)
  have hω := hx.omegaLimitSet_subset_closure hK hxK hM (fun y hy => husc y (hKD hy))
    (fun y hy => hconv y (hKD hy)) (fun y hy => hclosed y (hKD hy)) hV.isOpen hKD
    hV.locallyLipschitzOn hV.isClarkeRegularAt fun y hy => hV.lie_nonpos y (hKD hy)
  -- the zeros of the set-valued Lie derivative in `K` are at most `x_eq`
  have hZ : K ∩ {y | 0 ∈ setValuedLieDerivative S.F f y} ⊆ {x_eq} := by
    rintro y ⟨hyK, hy0⟩
    by_contra hne
    exact lt_irrefl _ (hV.lie_neg y (hKD hyK) hne 0 hy0)
  have hωx : omegaLimitSet x ⊆ {x_eq} :=
    hω.trans ((closure_mono hZ).trans closure_singleton.subset)
  simpa [nhdsSet_singleton] using
    tendsto_nhdsSet_of_omegaLimitSet_subset hK ((eventually_ge_atTop 0).mono hxK) hωx

end DifferentialInclusion
