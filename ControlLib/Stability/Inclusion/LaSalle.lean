/-
Copyright (c) 2026 Francesco Bullo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Francesco Bullo
-/
module

public import ControlLib.ODEs.InclusionConvergence
public import ControlLib.ODEs.PicardLindelof
public import ControlLib.Analysis.OmegaLimit
public import Architect

/-!
# `Stability.Inclusion.LaSalle` — the invariance principle for differential inclusions

A bounded solution of a differential inclusion `ẋ ∈ F(x)` approaches the largest weakly invariant
set on which a nonsmooth Lyapunov-like function cannot decrease.  The hypotheses on `F` are those
of the convergence theorem on a compact set `K` containing the solution: upper semicontinuity,
closed convex values and bounded velocities.

## Main results

* `IsSolutionOn.isWeaklyInvariant_omegaLimitSet`: the ω-limit set of a solution staying in `K` is
  weakly invariant.
* `IsSolutionOn.exists_forall_mem_omegaLimitSet_eq`: a locally Lipschitz regular function with
  nonpositive set-valued Lie derivative on `K` is constant on the ω-limit set.
* `IsSolutionOn.omegaLimitSet_subset_closure`: the ω-limit set lies in the closure of the points
  of `K` where `0` belongs to the set-valued Lie derivative.
* `IsSolutionOn.tendsto_infDist_largestWeaklyInvariantSubset` and
  `IsSolutionOn.exists_tendsto_of_finite`: the invariance principle, with its version for a finite
  limit set.

## Implementation notes

The solution starting at an ω-limit point is obtained as a limit of time shifts along an
ultrafilter, through a cluster point in the product topology on curves.  Pointwise convergence is
uniform on segments because the shifts are Lipschitz with one constant
(`tendstoUniformlyOn_of_tendsto_of_lipschitzOnWith`), and the convergence theorem
(`isSolutionOn_of_tendstoUniformlyOn`) makes the limit a solution.  No diagonal argument is
needed.

The limit set is described with a closure, `closure (K ∩ {y | 0 ∈ L̃_F f(y)})`.  The derivative of
`f` along a solution in the ω-limit set vanishes only almost everywhere, so the points where
`0 ∈ L̃_F f` are only known to accumulate at each ω-limit point.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal

namespace DifferentialInclusion

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] {S : DifferentialInclusion E} {x : ℝ → E} {K : Set E} {M : ℝ≥0}

/-- **The ω-limit set of a solution is weakly invariant.**  Let `x` be a solution on `[0, ∞)`
staying in a compact set `K` on which `F` is upper semicontinuous with closed convex values and
velocities bounded by `M`.  Then through every point of the ω-limit set of `x` passes a solution
on `[0, ∞)` that stays in the ω-limit set.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
Theorem 2. -/
@[blueprint "thm:differentialInclusion-isSolutionOn-isWeaklyInvariant-omegaLimitSet"
  (title := "The ω-limit set of a solution is weakly invariant")
  (statement := /-- Let $E$ be finite-dimensional, $K \subseteq E$ compact, and $x$ a solution
    of $\dot x \in F(x)$ on $[0, \infty)$ (\cref{def:differentialInclusion-isSolutionOn}) with
    $x(t) \in K$ for $t \ge 0$.  Assume that, for every $y \in K$, $F$ is upper hemicontinuous at
    $y$, $F(y)$ is closed and convex, and $\|w\| \le M$ for $w \in F(y)$.  Then the $\omega$-limit
    set of $x$ (\cref{def:omegaLimitSet}) is weakly invariant
    (\cref{def:differentialInclusion-isWeaklyInvariant}).

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), Theorem 2. -/)
  (proof := /-- Let $p$ be an $\omega$-limit point and choose an ultrafilter on times, finer than
    $t \to \infty$, along which $x(t) \to p$.  The shifts $y_\tau(s) = x(\tau + \max(s, 0))$ take
    values in $K$, so in the product topology they have a cluster point $Y$ along this
    ultrafilter, and along a finer ultrafilter $y_\tau \to Y$ pointwise.  The shifts are
    $M$-Lipschitz, so the convergence is uniform on every $[0, k]$
    (\cref{lem:tendstoUniformlyOn-of-tendsto-of-lipschitzOnWith}), and $Y$ is a solution on
    $[0, k]$ by the convergence theorem
    (\cref{thm:differentialInclusion-isSolutionOn-of-tendstoUniformlyOn}), hence on
    $[0, \infty)$ (\cref{lem:differentialInclusion-isSolutionOn-Ici-of-forall-Icc}).  Finally
    $Y(0) = p$, and each $Y(s)$ is a limit of values $x(\tau + s)$ at arbitrarily late times, so
    it lies in the $\omega$-limit set. -/)]
theorem IsSolutionOn.isWeaklyInvariant_omegaLimitSet (hx : S.IsSolutionOn x (Ici 0))
    (hK : IsCompact K) (hxK : ∀ t, 0 ≤ t → x t ∈ K) (hM : ∀ y ∈ K, ∀ w ∈ S.F y, ‖w‖ ≤ M)
    (husc : ∀ y ∈ K, UpperHemicontinuousAt S.F y) (hconv : ∀ y ∈ K, Convex ℝ (S.F y))
    (hclosed : ∀ y ∈ K, IsClosed (S.F y)) : S.IsWeaklyInvariant (omegaLimitSet x) := by
  intro p hp
  obtain ⟨U, hU, hUp⟩ := mapClusterPt_iff_ultrafilter.1 hp
  -- `x` is `M`-Lipschitz on `[0, ∞)`
  have hxL : LipschitzOnWith M x (Ici 0) :=
    hx.lipschitzOnWith ordConnected_Ici fun t ht w hw => hM _ (hxK t ht) w hw
  -- the time shifts of `x`, extended to negative times by their value at `0`
  set y : ℝ → ℝ → E := fun τ s => x (τ + max s 0) with hy_def
  have hτ0 : ∀ᶠ τ in (U : Filter ℝ), 0 ≤ τ := hU (eventually_ge_atTop 0)
  have hyK : ∀ᶠ τ in (U : Filter ℝ), y τ ∈ univ.pi fun _ : ℝ => K :=
    hτ0.mono fun τ hτ s _ => hxK _ (add_nonneg hτ (le_max_right _ _))
  obtain ⟨Y, -, hY⟩ := (isCompact_univ_pi fun _ : ℝ => hK).exists_mapClusterPt
    (f := (U : Filter ℝ)) (u := y) (le_principal_iff.2 hyK)
  obtain ⟨V, hVU, hVY⟩ := mapClusterPt_iff_ultrafilter.1 hY
  have hVtop : (V : Filter ℝ) ≤ atTop := hVU.trans hU
  have hpt : ∀ s, Tendsto (fun τ => y τ s) V (𝓝 (Y s)) := tendsto_pi_nhds.1 hVY
  have hτ0' : ∀ᶠ τ in (V : Filter ℝ), 0 ≤ τ := hVtop (eventually_ge_atTop 0)
  have hY0 : Y 0 = p :=
    tendsto_nhds_unique (hpt 0) ((hUp.mono_left hVU).congr fun τ => by simp [hy_def])
  have hYK : ∀ s, 0 ≤ s → Y s ∈ K := fun s _ => hK.isClosed.mem_of_tendsto (hpt s)
    (hτ0'.mono fun τ hτ => hxK _ (add_nonneg hτ (le_max_right _ _)))
  -- on every `[0, k]` the shifts are solutions converging uniformly to `Y`
  have hsolk : ∀ k : ℕ, S.IsSolutionOn Y (Icc 0 k) := by
    intro k
    have hsol : ∀ᶠ τ in (V : Filter ℝ), S.IsSolutionOn (y τ) (Icc 0 k) :=
      hτ0'.mono fun τ hτ => by
        refine ((hx.comp_add τ).mono fun s hs => ?_).congr fun s hs => ?_
        · rw [mem_neg_vadd_set_iff, vadd_eq_add]
          exact add_nonneg hτ hs.1
        · change x (s + τ) = x (τ + max s 0)
          rw [max_eq_left hs.1, add_comm]
    have hLip : ∀ᶠ τ in (V : Filter ℝ), LipschitzOnWith M (y τ) (Icc 0 k) :=
      hτ0'.mono fun τ hτ => LipschitzOnWith.of_dist_le_mul fun s hs s' hs' => by
        simp only [hy_def, max_eq_left hs.1, max_eq_left hs'.1]
        calc dist (x (τ + s)) (x (τ + s')) ≤ M * dist (τ + s) (τ + s') :=
              hxL.dist_le_mul _ (add_nonneg hτ hs.1) _ (add_nonneg hτ hs'.1)
          _ = M * dist s s' := by rw [dist_add_left]
    refine isSolutionOn_of_tendstoUniformlyOn hsol
      (hτ0'.mono fun τ hτ t _ w hw => hM _ (hxK _ (add_nonneg hτ (le_max_right _ _))) w hw)
      (tendstoUniformlyOn_of_tendsto_of_lipschitzOnWith isCompact_Icc hLip fun s _ => hpt s)
      (fun t ht => husc _ (hYK t ht.1)) (fun t ht => hconv _ (hYK t ht.1))
      (fun t ht => hclosed _ (hYK t ht.1))
  refine ⟨Y, hY0, isSolutionOn_Ici_of_forall_Icc hsolk, fun s hs => ?_⟩
  -- `Y s` is a limit of values of `x` at arbitrarily late times
  rw [mem_omegaLimitSet_iff]
  intro W hW
  rw [frequently_atTop]
  intro T
  have hW' : ∀ᶠ τ in (V : Filter ℝ), y τ s ∈ W := hpt s hW
  obtain ⟨τ, hτW, hτT⟩ := (hW'.and (hVtop (eventually_ge_atTop T))).exists
  refine ⟨τ + s, by linarith, ?_⟩
  simpa [hy_def, max_eq_left hs] using hτW

end Normed

section Inner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] {S : DifferentialInclusion E} {x : ℝ → E} {K D : Set E} {M : ℝ≥0}
  {f : E → ℝ}

/-- **A nonincreasing function is constant on the ω-limit set.**  Let `x` be a solution on
`[0, ∞)` staying in a compact set `K`, inside an open set `D` on which `f` is locally Lipschitz and
regular.  If every element of the set-valued Lie derivative of `f` is nonpositive on `K`, then
`f` takes a single value on the ω-limit set of `x`.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
Theorem 2. -/
@[blueprint "lem:differentialInclusion-isSolutionOn-exists-forall-mem-omegaLimitSet-eq"
  (title := "A nonincreasing function is constant on the ω-limit set")
  (latexEnv := "lemma")
  (statement := /-- Let $E$ be a finite-dimensional real inner product space, $K \subseteq D$
    with $K$ compact and $D$ open, $f$ locally Lipschitz on $D$ and regular at every point of $D$
    (\cref{def:isClarkeRegularAt}), with every element of $\widetilde{\mathcal{L}}_F f(y)$
    nonpositive for $y \in K$ (\cref{def:setValuedLieDerivative}).  If $x$ is a solution on
    $[0, \infty)$ with $x(t) \in K$ for $t \ge 0$, then $f$ is constant on the $\omega$-limit set
    of $x$ (\cref{def:omegaLimitSet}).

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), Theorem 2. -/)
  (proof := /-- $f \circ x$ is nonincreasing on $[0, \infty)$
    (\cref{lem:differentialInclusion-isSolutionOn-antitoneOn-comp}) and bounded below, since $f$
    is continuous on the compact $K$, so $f(x(t))$ converges to some $c$.  By continuity $f = c$
    at every $\omega$-limit point (\cref{lem:eq-of-tendsto-of-mem-omegaLimitSet}). -/)]
theorem IsSolutionOn.exists_forall_mem_omegaLimitSet_eq (hx : S.IsSolutionOn x (Ici 0))
    (hK : IsCompact K) (hxK : ∀ t, 0 ≤ t → x t ∈ K) (hD : IsOpen D) (hKD : K ⊆ D)
    (hf : LocallyLipschitzOn D f) (hreg : ∀ y ∈ D, IsClarkeRegularAt f y)
    (hle : ∀ y ∈ K, ∀ c ∈ setValuedLieDerivative S.F f y, c ≤ 0) :
    ∃ c, ∀ p ∈ omegaLimitSet x, f p = c := by
  have hanti : AntitoneOn (fun t => f (x t)) (Ici 0) := fun s hs t _ hst =>
    (hx.mono (Icc_subset_Ici_self : Icc (0 : ℝ) t ⊆ Ici 0)).antitoneOn_comp hD hf hreg
      (fun r hr => hKD (hxK r hr.1)) (fun r hr => hle _ (hxK r hr.1)) ⟨hs, hst⟩
      ⟨le_trans hs hst, le_rfl⟩ hst
  set g : ℝ → ℝ := fun t => f (x (max t 0)) with hg_def
  have hgA : Antitone g := fun s t hst =>
    hanti (le_max_right s 0 : (0 : ℝ) ≤ max s 0) (le_max_right t 0 : (0 : ℝ) ≤ max t 0)
      (max_le_max hst le_rfl)
  obtain ⟨m, hm⟩ := hK.bddBelow_image (hf.continuousOn.mono hKD)
  have hgB : BddBelow (range g) :=
    ⟨m, by
      rintro _ ⟨t, rfl⟩
      exact hm (mem_image_of_mem f (hxK _ (le_max_right t 0)))⟩
  have hlim : Tendsto (fun t => f (x t)) atTop (𝓝 (⨅ t, g t)) :=
    (tendsto_atTop_ciInf hgA hgB).congr' ((eventually_ge_atTop 0).mono fun t ht => by
      simp [hg_def, max_eq_left ht])
  refine ⟨⨅ t, g t, fun p hp => ?_⟩
  have hpK : p ∈ K := omegaLimitSet_subset_of_eventually_mem hK.isClosed
    ((eventually_ge_atTop 0).mono hxK) hp
  exact eq_of_tendsto_of_mem_omegaLimitSet
    (hf.continuousOn.continuousAt (hD.mem_nhds (hKD hpK))) hlim hp

/-- **The ω-limit set lies where the Lie derivative can vanish.**  Under the hypotheses of the
invariance principle, the ω-limit set of `x` lies in the closure of the points `y ∈ K` with
`0 ∈ L̃_F f(y)`.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
Theorem 2. -/
@[blueprint "lem:differentialInclusion-isSolutionOn-omegaLimitSet-subset-closure"
  (title := "The ω-limit set and the zeros of the Lie derivative")
  (latexEnv := "lemma")
  (statement := /-- Under the hypotheses of
    \cref{thm:differentialInclusion-isSolutionOn-isWeaklyInvariant-omegaLimitSet} and
    \cref{lem:differentialInclusion-isSolutionOn-exists-forall-mem-omegaLimitSet-eq}, the
    $\omega$-limit set of $x$ lies in the closure of
    $K \cap \{y : 0 \in \widetilde{\mathcal{L}}_F f(y)\}$.

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), Theorem 2. -/)
  (proof := /-- Let $p$ be an $\omega$-limit point and $Y$ a solution through $p$ staying in the
    $\omega$-limit set
    (\cref{thm:differentialInclusion-isSolutionOn-isWeaklyInvariant-omegaLimitSet}).  On the
    $\omega$-limit set $f$ is a constant $c$
    (\cref{lem:differentialInclusion-isSolutionOn-exists-forall-mem-omegaLimitSet-eq}), so
    $f \circ Y$ has derivative $0$ on $(0, 1)$, and
    $0 \in \widetilde{\mathcal{L}}_F f(Y(s))$ for almost every $s \in (0, 1)$
    (\cref{thm:differentialInclusion-isSolutionOn-ae-deriv-comp-mem-setValuedLieDerivative}).
    Such $s$ exist arbitrarily close to $0$, and $Y(s) \to p$ as $s \to 0^+$. -/)]
theorem IsSolutionOn.omegaLimitSet_subset_closure (hx : S.IsSolutionOn x (Ici 0))
    (hK : IsCompact K) (hxK : ∀ t, 0 ≤ t → x t ∈ K) (hM : ∀ y ∈ K, ∀ w ∈ S.F y, ‖w‖ ≤ M)
    (husc : ∀ y ∈ K, UpperHemicontinuousAt S.F y) (hconv : ∀ y ∈ K, Convex ℝ (S.F y))
    (hclosed : ∀ y ∈ K, IsClosed (S.F y)) (hD : IsOpen D) (hKD : K ⊆ D)
    (hf : LocallyLipschitzOn D f) (hreg : ∀ y ∈ D, IsClarkeRegularAt f y)
    (hle : ∀ y ∈ K, ∀ c ∈ setValuedLieDerivative S.F f y, c ≤ 0) :
    omegaLimitSet x ⊆ closure (K ∩ {y | 0 ∈ setValuedLieDerivative S.F f y}) := by
  obtain ⟨c, hc⟩ := hx.exists_forall_mem_omegaLimitSet_eq hK hxK hD hKD hf hreg hle
  have hωK : omegaLimitSet x ⊆ K :=
    omegaLimitSet_subset_of_eventually_mem hK.isClosed ((eventually_ge_atTop 0).mono hxK)
  intro p hp
  obtain ⟨Y, hY0, hYsol, hYω⟩ :=
    hx.isWeaklyInvariant_omegaLimitSet hK hxK hM husc hconv hclosed p hp
  have hYK : ∀ s, 0 ≤ s → Y s ∈ K := fun s hs => hωK (hYω s hs)
  -- `0 ∈ L̃_F f(Y s)` for almost every `s ∈ (0, 1)`
  have hae := (hYsol.mono (Icc_subset_Ici_self : Icc (0 : ℝ) 1 ⊆ Ici 0))
    |>.ae_deriv_comp_mem_setValuedLieDerivative hD hf hreg fun s hs => hKD (hYK s hs.1)
  have hzero : ∀ᵐ s, s ∈ Ioo (0 : ℝ) 1 → 0 ∈ setValuedLieDerivative S.F f (Y s) := by
    filter_upwards [hae] with s hs hsI
    have hderiv : deriv (fun r => f (Y r)) s = 0 := by
      have hconst : (fun r => f (Y r)) =ᶠ[𝓝 s] fun _ => c := by
        filter_upwards [Ioi_mem_nhds hsI.1] with r hr using hc _ (hYω r (le_of_lt hr))
      rw [hconst.deriv_eq, deriv_const]
    rw [← hderiv]
    exact hs (Ioo_subset_Icc_self hsI)
  -- `Y s → p` as `s → 0⁺`
  rw [mem_closure_iff_nhds]
  intro W hW
  have hYc : Tendsto Y (𝓝[>] 0) (𝓝 p) := hY0 ▸
    ((hYsol.continuousOn ordConnected_Ici) 0 self_mem_Ici).mono_left
      (nhdsWithin_mono _ Ioi_subset_Ici_self)
  obtain ⟨δ, hδ, hδW⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hYc hW)
  have hδ' : (0 : ℝ) < δ := hδ
  have hne : (ae (volume.restrict (Ioo (0 : ℝ) (min δ 1)))).NeBot :=
    ae_restrict_neBot.2 (by simp [hδ'])
  obtain ⟨s, hsI, hsZ⟩ := ((ae_restrict_mem measurableSet_Ioo).and
    (ae_restrict_of_ae (s := Ioo (0 : ℝ) (min δ 1)) hzero)).exists
  have hs1 : s ∈ Ioo (0 : ℝ) 1 := ⟨hsI.1, hsI.2.trans_le (min_le_right _ _)⟩
  exact ⟨Y s, hδW ⟨hsI.1, hsI.2.trans_le (min_le_left _ _)⟩, hYK s hsI.1.le, hsZ hs1⟩

/-- **Invariance principle.**  Let `x` be a solution on `[0, ∞)` staying in a compact set `K` on
which `F` is upper semicontinuous with closed convex values and bounded velocities, and let `f`
be locally Lipschitz and regular on an open set containing `K`, with nonpositive set-valued Lie
derivative on `K`.  Then `x` approaches the largest weakly invariant subset of the closure of
`K ∩ {y | 0 ∈ L̃_F f(y)}`.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
Theorem 2. -/
@[blueprint "thm:differentialInclusion-isSolutionOn-tendsto-infDist-largestWeaklyInvariantSubset"
  (title := "Invariance principle for differential inclusions")
  (statement := /-- Under the hypotheses of
    \cref{lem:differentialInclusion-isSolutionOn-omegaLimitSet-subset-closure}, let $\mathcal{M}$
    be the largest weakly invariant subset
    (\cref{def:differentialInclusion-largestWeaklyInvariantSubset}) of the closure of
    $K \cap \{y : 0 \in \widetilde{\mathcal{L}}_F f(y)\}$.  Then
    $\operatorname{dist}(x(t), \mathcal{M}) \to 0$ as $t \to \infty$.  When $K$ is strongly
    invariant and $x(0) \in K$, the hypothesis $x(t) \in K$ holds
    (\cref{lem:differentialInclusion-isStronglyInvariant-mem-of-isSolutionOn-Ici}).

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), Theorem 2. -/)
  (proof := /-- The $\omega$-limit set of $x$ is weakly invariant
    (\cref{thm:differentialInclusion-isSolutionOn-isWeaklyInvariant-omegaLimitSet}) and lies in
    that closure (\cref{lem:differentialInclusion-isSolutionOn-omegaLimitSet-subset-closure}), so
    it lies in $\mathcal{M}$.  It is nonempty and $x$ approaches it, since $x$ is bounded
    (\cref{ctds:ex:omegalimit-weakly-contracting:iii}). -/)]
theorem IsSolutionOn.tendsto_infDist_largestWeaklyInvariantSubset (hx : S.IsSolutionOn x (Ici 0))
    (hK : IsCompact K) (hxK : ∀ t, 0 ≤ t → x t ∈ K) (hM : ∀ y ∈ K, ∀ w ∈ S.F y, ‖w‖ ≤ M)
    (husc : ∀ y ∈ K, UpperHemicontinuousAt S.F y) (hconv : ∀ y ∈ K, Convex ℝ (S.F y))
    (hclosed : ∀ y ∈ K, IsClosed (S.F y)) (hD : IsOpen D) (hKD : K ⊆ D)
    (hf : LocallyLipschitzOn D f) (hreg : ∀ y ∈ D, IsClarkeRegularAt f y)
    (hle : ∀ y ∈ K, ∀ c ∈ setValuedLieDerivative S.F f y, c ≤ 0) :
    Tendsto (fun t => infDist (x t) (S.largestWeaklyInvariantSubset
      (closure (K ∩ {y | 0 ∈ setValuedLieDerivative S.F f y})))) atTop (𝓝 0) := by
  have hω := (hx.isWeaklyInvariant_omegaLimitSet hK hxK hM husc hconv hclosed)
    |>.subset_largestWeaklyInvariantSubset
      (hx.omegaLimitSet_subset_closure hK hxK hM husc hconv hclosed hD hKD hf hreg hle)
  have hbdd : Bornology.IsBounded (x '' Ici 0) :=
    hK.isBounded.subset (image_subset_iff.2 fun t ht => hxK t ht)
  exact squeeze_zero (fun _ => infDist_nonneg)
    (fun _ => infDist_le_infDist_of_subset hω (nonempty_omegaLimitSet_of_isBounded hbdd))
    (tendsto_infDist_omegaLimitSet_of_isBounded hbdd)

/-- **Invariance principle, finite limit set.**  If, in the invariance principle, the largest
weakly invariant subset is finite, then the solution converges to one of its points.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
Theorem 2. -/
@[blueprint "thm:differentialInclusion-isSolutionOn-exists-tendsto-of-finite"
  (title := "Invariance principle, finite limit set")
  (statement := /-- In
    \cref{thm:differentialInclusion-isSolutionOn-tendsto-infDist-largestWeaklyInvariantSubset},
    if $\mathcal{M}$ is finite then $x(t)$ converges to a point of $\mathcal{M}$.

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), Theorem 2. -/)
  (proof := /-- $\mathcal{M}$ contains the nonempty $\omega$-limit set, and a continuous curve
    approaching a finite nonempty set converges to one of its points
    (\cref{ctds:sec:KS-invariance-principle:approach-points}). -/)]
theorem IsSolutionOn.exists_tendsto_of_finite (hx : S.IsSolutionOn x (Ici 0))
    (hK : IsCompact K) (hxK : ∀ t, 0 ≤ t → x t ∈ K) (hM : ∀ y ∈ K, ∀ w ∈ S.F y, ‖w‖ ≤ M)
    (husc : ∀ y ∈ K, UpperHemicontinuousAt S.F y) (hconv : ∀ y ∈ K, Convex ℝ (S.F y))
    (hclosed : ∀ y ∈ K, IsClosed (S.F y)) (hD : IsOpen D) (hKD : K ⊆ D)
    (hf : LocallyLipschitzOn D f) (hreg : ∀ y ∈ D, IsClarkeRegularAt f y)
    (hle : ∀ y ∈ K, ∀ c ∈ setValuedLieDerivative S.F f y, c ≤ 0)
    (hfin : (S.largestWeaklyInvariantSubset
      (closure (K ∩ {y | 0 ∈ setValuedLieDerivative S.F f y}))).Finite) :
    ∃ p ∈ S.largestWeaklyInvariantSubset
      (closure (K ∩ {y | 0 ∈ setValuedLieDerivative S.F f y})), Tendsto x atTop (𝓝 p) := by
  have hω := (hx.isWeaklyInvariant_omegaLimitSet hK hxK hM husc hconv hclosed)
    |>.subset_largestWeaklyInvariantSubset
      (hx.omegaLimitSet_subset_closure hK hxK hM husc hconv hclosed hD hKD hf hreg hle)
  have hbdd : Bornology.IsBounded (x '' Ici 0) :=
    hK.isBounded.subset (image_subset_iff.2 fun t ht => hxK t ht)
  exact exists_tendsto_of_tendsto_infDist_finite hfin
    ((nonempty_omegaLimitSet_of_isBounded hbdd).mono hω) (hx.continuousOn ordConnected_Ici)
    (hx.tendsto_infDist_largestWeaklyInvariantSubset hK hxK hM husc hconv hclosed hD hKD hf hreg
      hle)

end Inner

end DifferentialInclusion
