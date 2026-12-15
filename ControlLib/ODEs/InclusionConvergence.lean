/-
Copyright (c) 2026 Francesco Bullo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Francesco Bullo
-/
module

public import ControlLib.Systems.DifferentialInclusion
public import ControlLib.Analysis.Integrals
public import Architect

/-!
# Limits of solutions of differential inclusions

A uniform limit of solutions of `ẋ ∈ F(x)` with bounded velocities is again a solution, provided
`F` is upper semicontinuous with closed convex values along the limit.  This is the closure
property behind the existence theory of differential inclusions and behind the weak invariance of
ω-limit sets.

## Main results

* `DifferentialInclusion.isSolutionOn_of_tendstoUniformlyOn`: the convergence theorem, along an
  arbitrary nontrivial filter.
* `DifferentialInclusion.isSolutionOn_of_tendstoUniformlyOn_of_forall_subset`: the same for
  solutions of approximating inclusions `ẋ ∈ Fᵢ(x)` whose values lie in `F` evaluated at nearby
  points; Euler polygons are such approximate solutions.

## Implementation notes

The proof avoids weak topologies.  The limit is Lipschitz, hence differentiable almost everywhere.
At such a time `t`, the slope of each approximating solution over `[t, t + h]` is the average of
its velocity, which lies in a closed convex neighborhood of `F(x(t))` once `h` is small and the
approximation is close; the slope of the limit, and then its derivative, stay in that
neighborhood.  Shrinking the neighborhood places the derivative in `F(x(t))`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal

namespace DifferentialInclusion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] {S : DifferentialInclusion E}

/-- **Convergence theorem for approximate solutions.**  Let `xs i` be solutions on `[a, b]` of
inclusions `ẋ ∈ Fᵢ(x)`, with velocities bounded by `M`, converging uniformly on `[a, b]` to `x`
along a nontrivial filter.  Assume that for every `δ > 0`, eventually every value `Fᵢ(y)` lies in
the union of the values `F(z)` over `z` within `δ` of `y`.  If `F` is upper semicontinuous with
closed convex values at every point `x t`, then `x` is a solution of `ẋ ∈ F(x)` on `[a, b]`. -/
@[blueprint "thm:differentialInclusion-isSolutionOn-of-tendstoUniformlyOn-of-forall-subset"
  (title := "Convergence theorem for approximate solutions")
  (statement := /-- Let $E$ be finite-dimensional, and let $x_i$ be solutions of
    $\dot x \in F_i(x)$ on $[a, b]$ (\cref{def:differentialInclusion-isSolutionOn}) whose
    admissible velocities have norm at most $M$, converging uniformly on $[a, b]$ to $x$ along a
    nontrivial filter.  Assume that for every $\delta > 0$, eventually
    $F_i(y) \subseteq \bigcup_{\|z - y\| < \delta} F(z)$ for every $y$.  If, for every
    $t \in [a, b]$, $F$ is upper hemicontinuous at $x(t)$ and $F(x(t))$ is closed and convex,
    then $x$ is a solution of $\dot x \in F(x)$ on $[a, b]$. -/)
  (proof := /-- The $x_i$ are $M$-Lipschitz on $[a, b]$
    (\cref{lem:differentialInclusion-isSolutionOn-lipschitzOnWith}), so $x$ is $M$-Lipschitz,
    absolutely continuous, and differentiable at almost every interior time $t$.  Fix such $t$
    and $\eta > 0$, and choose $\rho > 0$ with $F(y) \subseteq C$ for $\|y - x(t)\| < \rho$,
    where $C$ is the closure of the $\eta$-thickening of $F(x(t))$, a closed convex set.  For
    $0 < h$ with $M h < \rho / 4$, $x_i$ within $\rho / 4$ of $x$ and
    $F_i(y) \subseteq \bigcup_{\|z - y\| < \rho / 4} F(z)$, every velocity of $x_i$ on
    $[t, t + h]$ lies in some $F(z)$ with $\|z - x(t)\| < \rho$, hence in $C$, so
    $(x_i(t + h) - x_i(t)) / h \in C$ (\cref{lem:inv-smul-intervalIntegral-mem-of-ae-mem}).
    Letting $x_i \to x$ and then $h \to 0^+$ gives $\dot x(t) \in C$, and intersecting over
    $\eta > 0$ gives $\dot x(t) \in F(x(t))$
    (\cref{thm:differentialInclusion-isSolutionOn-iff-ae-hasDerivAt}). -/)]
theorem isSolutionOn_of_tendstoUniformlyOn_of_forall_subset {ι : Type*} {l : Filter ι} [l.NeBot]
    {Ss : ι → DifferentialInclusion E} {xs : ι → ℝ → E} {x : ℝ → E} {a b : ℝ} {M : ℝ≥0}
    (hsol : ∀ᶠ i in l, (Ss i).IsSolutionOn (xs i) (Icc a b))
    (hM : ∀ᶠ i in l, ∀ t ∈ Icc a b, ∀ w ∈ (Ss i).F (xs i t), ‖w‖ ≤ M)
    (hF : ∀ δ > 0, ∀ᶠ i in l, ∀ y, (Ss i).F y ⊆ ⋃ z ∈ ball y δ, S.F z)
    (hlim : TendstoUniformlyOn xs x l (Icc a b))
    (husc : ∀ t ∈ Icc a b, UpperHemicontinuousAt S.F (x t))
    (hconv : ∀ t ∈ Icc a b, Convex ℝ (S.F (x t)))
    (hclosed : ∀ t ∈ Icc a b, IsClosed (S.F (x t))) :
    S.IsSolutionOn x (Icc a b) := by
  -- the limit is `M`-Lipschitz on `[a, b]`
  have hLip : ∀ᶠ i in l, LipschitzOnWith M (xs i) (Icc a b) :=
    (hsol.and hM).mono fun i hi => hi.1.lipschitzOnWith ordConnected_Icc hi.2
  have hxL : LipschitzOnWith M x (Icc a b) :=
    LipschitzOnWith.of_dist_le_mul fun s hs t ht =>
      le_of_tendsto ((hlim.tendsto_at hs).dist (hlim.tendsto_at ht))
        (hLip.mono fun i hi => hi.dist_le_mul s hs t ht)
  rw [isSolutionOn_iff_ae_hasDerivAt ordConnected_Icc]
  refine ⟨fun c d hcd hJ => (hxL.mono (by rwa [uIcc_of_le hcd])).absolutelyContinuousOnInterval,
    ?_⟩
  filter_upwards [hxL.ae_differentiableWithinAt_of_mem_real, ordConnected_Icc.ae_mem_interior]
    with t hdiff hint ht
  have htn : Icc a b ∈ 𝓝 t := mem_interior_iff_mem_nhds.1 (hint ht)
  have hd : HasDerivAt x (deriv x t) t := ((hdiff ht).differentiableAt htn).hasDerivAt
  refine ⟨deriv x t, ?_, hd⟩
  -- `deriv x t` lies in every closed thickening of `F (x t)`
  rw [← (hclosed t ht).closure_eq, closure_eq_iInter_cthickening, mem_iInter₂]
  intro η hη
  obtain ⟨ρ, hρ, hρF⟩ : ∃ ρ > 0, ∀ y, dist y (x t) < ρ → S.F y ⊆ thickening η (S.F (x t)) :=
    Metric.eventually_nhds_iff.1 (upperHemicontinuousAt_iff_forall_isOpen.1 (husc t ht) _
      isOpen_thickening (self_subset_thickening hη _))
  set C := closure (thickening η (S.F (x t))) with hC_def
  have hCconv : Convex ℝ C := ((hconv t ht).thickening η).closure
  have hCc : IsClosed C := isClosed_closure
  refine closure_thickening_subset_cthickening η _ ?_
  -- short times `h`: `t + h ∈ [a, b]` and `M h < ρ / 4`
  have h1 : ∀ᶠ h in 𝓝[>] (0 : ℝ), t + h ∈ Icc a b := by
    have hmove : Tendsto (fun h : ℝ => t + h) (𝓝[>] 0) (𝓝 t) := by
      simpa using (tendsto_const_nhds (x := t)).add
        ((tendsto_id (x := 𝓝[>] (0 : ℝ))).mono_right nhdsWithin_le_nhds)
    exact hmove htn
  have h2 : ∀ᶠ h in 𝓝[>] (0 : ℝ), (M : ℝ) * h < ρ / 4 := by
    have hlin : Tendsto (fun h : ℝ => (M : ℝ) * h) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_const_mul (M : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
    exact hlin (Iio_mem_nhds (by positivity))
  have hslope : ∀ᶠ h in 𝓝[>] (0 : ℝ), h⁻¹ • (x (t + h) - x t) ∈ C := by
    filter_upwards [h1, h2, self_mem_nhdsWithin] with h hth hMh hh
    have hh : 0 < h := hh
    have hseg : Icc t (t + h) ⊆ Icc a b := Icc_subset_Icc ht.1 hth.2
    -- the slopes of the approximating solutions lie in `C`
    have hev : ∀ᶠ i in l, h⁻¹ • (xs i (t + h) - xs i t) ∈ C := by
      filter_upwards [hsol, Metric.tendstoUniformlyOn_iff.1 hlim (ρ / 4) (by positivity),
        hF (ρ / 4) (by positivity)] with i hi hclose hFi
      obtain ⟨v, hvF, hv⟩ := hi
      obtain ⟨hint, heq⟩ := hv t (t + h) (by linarith) hseg
      rw [heq]
      refine inv_smul_intervalIntegral_mem_of_ae_mem hCconv hCc hh hint ?_
      filter_upwards [hvF] with s hs hsI
      have hsab : s ∈ Icc a b := hseg (Ioc_subset_Icc_self hsI)
      obtain ⟨z, hz, hvz⟩ := mem_iUnion₂.1 (hFi _ (hs hsab))
      refine subset_closure (hρF z ?_ hvz)
      have hxs : dist (x s) (x t) ≤ ρ / 4 :=
        calc dist (x s) (x t) ≤ M * dist s t := hxL.dist_le_mul s hsab t ht
          _ ≤ M * h := by
            gcongr
            rw [Real.dist_eq, abs_of_nonneg (by linarith [hsI.1])]
            linarith [hsI.2]
          _ ≤ ρ / 4 := hMh.le
      have hz' : dist z (xs i s) < ρ / 4 := hz
      have hcl : dist (xs i s) (x s) < ρ / 4 := by rw [dist_comm]; exact hclose s hsab
      calc dist z (x t) ≤ dist z (xs i s) + dist (xs i s) (x s) + dist (x s) (x t) :=
            dist_triangle4 _ _ _ _
        _ < ρ := by linarith
    exact hCc.mem_of_tendsto
      (((hlim.tendsto_at hth).sub (hlim.tendsto_at ht)).const_smul h⁻¹) hev
  exact hCc.mem_of_tendsto hd.tendsto_slope_zero_right hslope

/-- **Convergence theorem.**  Let solutions `xs i` of `ẋ ∈ F(x)` on `[a, b]`, with velocities
bounded by `M`, converge uniformly on `[a, b]` to `x` along a nontrivial filter.  If `F` is upper
semicontinuous with closed convex values at every point `x t`, then `x` is a solution on
`[a, b]`.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
convergence theorem. -/
@[blueprint "thm:differentialInclusion-isSolutionOn-of-tendstoUniformlyOn"
  (title := "Convergence theorem")
  (statement := /-- Let $E$ be finite-dimensional and let $x_i$ be solutions of
    $\dot x \in F(x)$ on $[a, b]$ (\cref{def:differentialInclusion-isSolutionOn}) whose admissible
    velocities have norm at most $M$, converging uniformly on $[a, b]$ to $x$ along a nontrivial
    filter.  If, for every $t \in [a, b]$, $F$ is upper hemicontinuous at $x(t)$ and $F(x(t))$ is
    closed and convex, then $x$ is a solution on $[a, b]$.

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), convergence theorem. -/)
  (proof := /-- Apply the convergence theorem for approximate solutions
    (\cref{thm:differentialInclusion-isSolutionOn-of-tendstoUniformlyOn-of-forall-subset}) with
    $F_i = F$. -/)]
theorem isSolutionOn_of_tendstoUniformlyOn {ι : Type*} {l : Filter ι} [l.NeBot]
    {xs : ι → ℝ → E} {x : ℝ → E} {a b : ℝ} {M : ℝ≥0}
    (hsol : ∀ᶠ i in l, S.IsSolutionOn (xs i) (Icc a b))
    (hM : ∀ᶠ i in l, ∀ t ∈ Icc a b, ∀ w ∈ S.F (xs i t), ‖w‖ ≤ M)
    (hlim : TendstoUniformlyOn xs x l (Icc a b))
    (husc : ∀ t ∈ Icc a b, UpperHemicontinuousAt S.F (x t))
    (hconv : ∀ t ∈ Icc a b, Convex ℝ (S.F (x t)))
    (hclosed : ∀ t ∈ Icc a b, IsClosed (S.F (x t))) :
    S.IsSolutionOn x (Icc a b) :=
  isSolutionOn_of_tendstoUniformlyOn_of_forall_subset (Ss := fun _ => S) hsol hM
    (fun _ hδ => Eventually.of_forall fun _ y _ hv => mem_iUnion₂.2 ⟨y, mem_ball_self hδ, hv⟩)
    hlim husc hconv hclosed

end DifferentialInclusion
