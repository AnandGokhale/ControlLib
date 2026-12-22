/-
Copyright (c) 2026 Francesco Bullo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Francesco Bullo
-/
module

public import ControlLib.Systems.DifferentialInclusion
public import ControlLib.Contraction.Norms.CurveNormDerivative
public import Architect

/-!
# Uniqueness of solutions of differential inclusions

On a finite-dimensional real inner product space, a one-sided Lipschitz bound
`⟪v - v', y - y'⟫ ≤ L ‖y - y'‖²` for all `v ∈ F(y)`, `v' ∈ F(y')` makes solutions of `ẋ ∈ F(x)`
unique forward in time.  A bound that holds only near each point is enough, and for a vector
field it covers the locally Lipschitz case.

## Main results

* `DifferentialInclusion.IsSolutionOn.norm_sub_le_exp_of_setValuedOneSidedLipschitzOn`: two
  solutions with values in a set on which `F` is one-sided Lipschitz with constant `L` satisfy
  `‖x(t) - y(t)‖ ≤ e^{L (t - t₀)} ‖x(t₀) - y(t₀)‖`.
* `DifferentialInclusion.IsSolutionOn.eqOn_of_setValuedOneSidedLipschitzOn`: forward uniqueness
  for a bound that holds for every pair of points.
* `DifferentialInclusion.IsSolutionOn.eqOn_of_forall_exists_setValuedOneSidedLipschitzOn`: the
  same when the bound holds on a neighborhood of each point.
* `DifferentialInclusion.IsSolutionOn.eqOn_ofVectorField_of_oneSidedLipschitz` and
  `DifferentialInclusion.IsSolutionOn.eqOn_ofVectorField_of_locallyLipschitz`: uniqueness for
  `ẋ = X(x)`.
* `DifferentialInclusion.IsSolutionOn.eqOn_filippov_of_essOneSidedLipschitzOn`: uniqueness of
  Filippov solutions when `X` is one-sided Lipschitz for almost every pair of points near each
  point.

## Implementation notes

The bound must hold for every pair of points.  A bound for almost every pair `y, y'` does not
imply uniqueness: `F(x) = {1}` for `x ≠ 0` and `F(0) = [0, 1]` satisfies it with `L = 0`, and both
`x(t) = t` and `x(t) = 0` on `[0, 1]` are solutions from `0`.  The results here ask for the bound
for every pair.  Existence for continuous vector fields is Peano's theorem (`peano`).
-/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace DifferentialInclusion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  {S : DifferentialInclusion H} {x y : ℝ → H} {t₀ t₁ L : ℝ} {C : Set H}

/-- **Trajectory estimate for a one-sided Lipschitz inclusion**: if `F` is one-sided Lipschitz
with constant `L` on `C`, two solutions on `[t₀, t₁]` with values in `C` satisfy
`‖x(t) - y(t)‖ ≤ e^{L (t - t₀)} ‖x(t₀) - y(t₀)‖`. -/
@[blueprint "thm:differentialInclusion-isSolutionOn-norm-sub-le-exp-of-setValuedOneSidedLipschitzOn"
  (title := "Trajectory estimate for one-sided Lipschitz inclusions")
  (statement := /-- Let $H$ be a finite-dimensional real inner product space and $F$ one-sided
    Lipschitz with constant $L$ on $C \subseteq H$ (\cref{def:setValuedOneSidedLipschitzOn}).  If
    $x$ and $y$ are solutions of $\dot x \in F(x)$ on $[t_0, t_1]$
    (\cref{def:differentialInclusion-isSolutionOn}) with values in $C$, then for every
    $t \in [t_0, t_1]$
    \[ \|x(t) - y(t)\| \le e^{L (t - t_0)} \|x(t_0) - y(t_0)\|. \] -/)
  (proof := /-- The difference $x - y$ is absolutely continuous, with derivative
    $\dot x - \dot y$ at almost every time, and
    $\langle \dot x - \dot y, x - y \rangle \le L \|x - y\|^2$ there because
    $\dot x(t) \in F(x(t))$ and $\dot y(t) \in F(y(t))$.  The exponential bound from a pairing
    bound (\cref{thm:norm-le-exp-integral-of-pairing-le}) for the inner product
    (\cref{def:regularPairing-ofInner}) with the constant rate $L$ concludes. -/)]
theorem IsSolutionOn.norm_sub_le_exp_of_setValuedOneSidedLipschitzOn
    (hF : SetValuedOneSidedLipschitzOn L S.F C)
    (hx : S.IsSolutionOn x (Icc t₀ t₁)) (hy : S.IsSolutionOn y (Icc t₀ t₁))
    (hxC : ∀ t ∈ Icc t₀ t₁, x t ∈ C) (hyC : ∀ t ∈ Icc t₀ t₁, y t ∈ C) :
    ∀ t ∈ Icc t₀ t₁, ‖x t - y t‖ ≤ Real.exp (L * (t - t₀)) * ‖x t₀ - y t₀‖ := by
  intro t ht
  have h01 : t₀ ≤ t₁ := ht.1.trans ht.2
  obtain ⟨hxac, hxd⟩ := (isSolutionOn_iff_ae_hasDerivAt ordConnected_Icc).1 hx
  obtain ⟨hyac, hyd⟩ := (isSolutionOn_iff_ae_hasDerivAt ordConnected_Icc).1 hy
  have key := (RegularPairing.ofInner H).norm_le_exp_integral_of_pairing_le
    (x := fun r => x r - y r) (w := fun r => deriv x r - deriv y r) (b := fun _ => L)
    intervalIntegrable_const ((hxac t₀ t₁ h01 le_rfl).sub (hyac t₀ t₁ h01 le_rfl))
    (by
      filter_upwards [hxd, hyd] with r hxr hyr hr
      obtain ⟨v, -, hv⟩ := hxr (Ioo_subset_Icc_self hr)
      obtain ⟨w, -, hw⟩ := hyr (Ioo_subset_Icc_self hr)
      simpa [hv.deriv, hw.deriv] using hv.fun_sub hw)
    (by
      filter_upwards [hxd, hyd] with r hxr hyr hr
      obtain ⟨v, hvF, hv⟩ := hxr (Ioo_subset_Icc_self hr)
      obtain ⟨w, hwF, hw⟩ := hyr (Ioo_subset_Icc_self hr)
      rw [hv.deriv, hw.deriv, RegularPairing.ofInner_apply]
      exact hF _ (hxC r (Ioo_subset_Icc_self hr)) _ (hyC r (Ioo_subset_Icc_self hr)) v hvF w hwF)
    t ht
  simpa [intervalIntegral.integral_const, mul_comm] using key

/-- **Forward uniqueness for one-sided Lipschitz inclusions**: if `F` is one-sided Lipschitz on
`C`, two solutions on `[t₀, t₁]` with values in `C` that agree at `t₀` agree on `[t₀, t₁]`.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
Proposition S3. -/
@[blueprint "thm:differentialInclusion-isSolutionOn-eqOn-of-setValuedOneSidedLipschitzOn"
  (title := "Forward uniqueness for one-sided Lipschitz inclusions")
  (statement := /-- In the setting of
    \cref{thm:differentialInclusion-isSolutionOn-norm-sub-le-exp-of-setValuedOneSidedLipschitzOn},
    if $x(t_0) = y(t_0)$, then $x(t) = y(t)$ for every $t \in [t_0, t_1]$.

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), Proposition~S3. -/)
  (proof := /-- The trajectory estimate
    (\cref{thm:differentialInclusion-isSolutionOn-norm-sub-le-exp-of-setValuedOneSidedLipschitzOn})
    bounds $\|x(t) - y(t)\|$ by $e^{L (t - t_0)} \cdot 0$. -/)]
theorem IsSolutionOn.eqOn_of_setValuedOneSidedLipschitzOn
    (hF : SetValuedOneSidedLipschitzOn L S.F C)
    (hx : S.IsSolutionOn x (Icc t₀ t₁)) (hy : S.IsSolutionOn y (Icc t₀ t₁))
    (hxC : ∀ t ∈ Icc t₀ t₁, x t ∈ C) (hyC : ∀ t ∈ Icc t₀ t₁, y t ∈ C) (h₀ : x t₀ = y t₀) :
    EqOn x y (Icc t₀ t₁) := fun t ht => by
  have h := hx.norm_sub_le_exp_of_setValuedOneSidedLipschitzOn hF hy hxC hyC t ht
  rw [h₀, sub_self, norm_zero, mul_zero] at h
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h)

/-- **Forward uniqueness under a local one-sided Lipschitz bound**: if every point has a
neighborhood on which `F` is one-sided Lipschitz, two solutions on `[t₀, t₁]` that agree at `t₀`
agree on `[t₀, t₁]`. -/
@[blueprint "thm:differentialInclusion-isSolutionOn-eqOn-of-locally-oneSidedLipschitz"
  (title := "Forward uniqueness under a local one-sided Lipschitz bound")
  (statement := /-- Let $H$ be a finite-dimensional real inner product space and assume that
    every $z \in H$ has a neighborhood $U$ on which $F$ is one-sided Lipschitz with some constant
    (\cref{def:setValuedOneSidedLipschitzOn}).  If $x$ and $y$ are solutions of
    $\dot x \in F(x)$ on $[t_0, t_1]$ (\cref{def:differentialInclusion-isSolutionOn}) with
    $x(t_0) = y(t_0)$, then $x(t) = y(t)$ for every $t \in [t_0, t_1]$. -/)
  (proof := /-- The set of $t \in [t_0, t_1]$ with $x(t) = y(t)$ is closed, because solutions
    are continuous, and contains $t_0$.  If $x(r) = y(r)$ with $r < t_1$, both solutions stay in
    a neighborhood of $x(r)$ on which $F$ is one-sided Lipschitz on some $[r, u]$ with $u > r$,
    and forward uniqueness
    (\cref{thm:differentialInclusion-isSolutionOn-eqOn-of-setValuedOneSidedLipschitzOn}) on
    $[r, u]$ shows that the set contains $[r, u]$.  A closed subset of $[t_0, t_1]$ that contains
    $t_0$ and a right neighborhood of each of its points below $t_1$ is all of
    $[t_0, t_1]$. -/)]
theorem IsSolutionOn.eqOn_of_forall_exists_setValuedOneSidedLipschitzOn
    (hF : ∀ z, ∃ U ∈ 𝓝 z, ∃ L, SetValuedOneSidedLipschitzOn L S.F U)
    (hx : S.IsSolutionOn x (Icc t₀ t₁)) (hy : S.IsSolutionOn y (Icc t₀ t₁)) (h₀ : x t₀ = y t₀) :
    EqOn x y (Icc t₀ t₁) := by
  rcases lt_or_ge t₁ t₀ with h10 | h01
  · intro t ht; exact absurd (ht.1.trans ht.2) (not_le.2 h10)
  have hxc := hx.continuousOn ordConnected_Icc
  have hyc := hy.continuousOn ordConnected_Icc
  have hclosed : IsClosed ({t | x t = y t} ∩ Icc t₀ t₁) := by
    have h := (hxc.sub hyc).preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_singleton (x := (0 : H)))
    convert h using 1
    ext t
    simp [sub_eq_zero, and_comm]
  refine fun t ht => IsClosed.Icc_subset_of_forall_mem_nhdsWithin hclosed h₀ ?_ ht
  rintro r ⟨hr, hrI⟩
  obtain ⟨U, hU, L, hUL⟩ := hF (x r)
  have hIcc : Icc t₀ t₁ ∈ 𝓝[≥] r := Icc_mem_nhdsGE_of_mem hrI
  have hxU : {t | x t ∈ U} ∈ 𝓝[≥] r :=
    nhdsWithin_le_of_mem hIcc ((hxc r (Ico_subset_Icc_self hrI)).preimage_mem_nhdsWithin hU)
  have hyU : {t | y t ∈ U} ∈ 𝓝[≥] r :=
    nhdsWithin_le_of_mem hIcc ((hyc r (Ico_subset_Icc_self hrI)).preimage_mem_nhdsWithin
      (by rw [← hr]; exact hU))
  obtain ⟨u, hru, hu⟩ := (mem_nhdsGE_iff_exists_Icc_subset.1
    (inter_mem (inter_mem hxU hyU) hIcc))
  have hsub : Icc r u ⊆ Icc t₀ t₁ := fun t ht => (hu ht).2
  have heq := (hx.mono hsub).eqOn_of_setValuedOneSidedLipschitzOn hUL (hy.mono hsub)
    (fun t ht => (hu ht).1.1) (fun t ht => (hu ht).1.2) hr
  exact mem_of_superset (Ico_mem_nhdsGT hru) fun t ht => heq (Ico_subset_Icc_self ht)

/-- **Uniqueness for one-sided Lipschitz vector fields**: if every point has a neighborhood on
which `⟪X y - X y', y - y'⟫ ≤ L ‖y - y'‖²`, two solutions of `ẋ = X(x)` on `[t₀, t₁]` that agree
at `t₀` agree on `[t₀, t₁]`.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
Proposition 2. -/
@[blueprint "thm:differentialInclusion-isSolutionOn-eqOn-ofVectorField-of-oneSidedLipschitz"
  (title := "Uniqueness for one-sided Lipschitz vector fields")
  (statement := /-- Let $H$ be a finite-dimensional real inner product space and $X : H \to H$.
    Assume that every $z \in H$ has a neighborhood $U$ and a constant $L$ with
    $\langle X(y) - X(y'), y - y' \rangle \le L \|y - y'\|^2$ for all $y, y' \in U$.  If $x$ and
    $y$ are solutions of $\dot x = X(x)$ on $[t_0, t_1]$
    (\cref{def:differentialInclusion-ofVectorField},
    \cref{def:differentialInclusion-isSolutionOn}) with $x(t_0) = y(t_0)$, then $x(t) = y(t)$ for
    every $t \in [t_0, t_1]$.

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), Proposition~2. -/)
  (proof := /-- The set-valued map $y \mapsto \{X(y)\}$ is one-sided Lipschitz on each such
    neighborhood (\cref{def:setValuedOneSidedLipschitzOn}), and forward uniqueness under a local
    bound
    (\cref{thm:differentialInclusion-isSolutionOn-eqOn-of-locally-oneSidedLipschitz})
    applies. -/)]
theorem IsSolutionOn.eqOn_ofVectorField_of_oneSidedLipschitz {X : H → H}
    (hX : ∀ z, ∃ U ∈ 𝓝 z, ∃ L : ℝ, ∀ y ∈ U, ∀ y' ∈ U,
      inner ℝ (X y - X y') (y - y') ≤ L * ‖y - y'‖ ^ 2)
    (hx : (ofVectorField X).IsSolutionOn x (Icc t₀ t₁))
    (hy : (ofVectorField X).IsSolutionOn y (Icc t₀ t₁)) (h₀ : x t₀ = y t₀) :
    EqOn x y (Icc t₀ t₁) := by
  refine hx.eqOn_of_forall_exists_setValuedOneSidedLipschitzOn (fun z => ?_) hy h₀
  obtain ⟨U, hU, L, hL⟩ := hX z
  refine ⟨U, hU, L, fun a ha a' ha' v hv v' hv' => ?_⟩
  rw [mem_singleton_iff.1 hv, mem_singleton_iff.1 hv']
  exact hL a ha a' ha'

/-- **Uniqueness for locally Lipschitz vector fields**: two solutions of `ẋ = X(x)` on
`[t₀, t₁]` that agree at `t₀` agree on `[t₀, t₁]` when `X` is locally Lipschitz.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
Corollary 1. -/
@[blueprint "cor:differentialInclusion-isSolutionOn-eqOn-ofVectorField-of-locallyLipschitz"
  (latexEnv := "corollary")
  (title := "Uniqueness for locally Lipschitz vector fields")
  (statement := /-- Let $H$ be a finite-dimensional real inner product space and $X : H \to H$
    locally Lipschitz.  If $x$ and $y$ are solutions of $\dot x = X(x)$ on $[t_0, t_1]$
    (\cref{def:differentialInclusion-ofVectorField},
    \cref{def:differentialInclusion-isSolutionOn}) with $x(t_0) = y(t_0)$, then $x(t) = y(t)$ for
    every $t \in [t_0, t_1]$.

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), Corollary~1. -/)
  (proof := /-- On a neighborhood where $X$ is Lipschitz with constant $K$, the Cauchy--Schwarz
    inequality gives
    $\langle X(y) - X(y'), y - y' \rangle \le \|X(y) - X(y')\| \|y - y'\| \le K \|y - y'\|^2$,
    and uniqueness for one-sided Lipschitz vector fields
    (\cref{thm:differentialInclusion-isSolutionOn-eqOn-ofVectorField-of-oneSidedLipschitz})
    applies. -/)]
theorem IsSolutionOn.eqOn_ofVectorField_of_locallyLipschitz {X : H → H} (hX : LocallyLipschitz X)
    (hx : (ofVectorField X).IsSolutionOn x (Icc t₀ t₁))
    (hy : (ofVectorField X).IsSolutionOn y (Icc t₀ t₁)) (h₀ : x t₀ = y t₀) :
    EqOn x y (Icc t₀ t₁) := by
  refine hx.eqOn_ofVectorField_of_oneSidedLipschitz (fun z => ?_) hy h₀
  obtain ⟨K, U, hU, hK⟩ := hX z
  refine ⟨U, hU, K, fun a ha a' ha' => ?_⟩
  calc inner ℝ (X a - X a') (a - a') ≤ ‖X a - X a'‖ * ‖a - a'‖ := real_inner_le_norm _ _
    _ ≤ (K * ‖a - a'‖) * ‖a - a'‖ := by
        gcongr
        simpa [dist_eq_norm] using hK.dist_le_mul a ha a' ha'
    _ = K * ‖a - a'‖ ^ 2 := by ring

/-- **Uniqueness of Filippov solutions**: if `X` is locally essentially bounded and every point has
a neighborhood on which `X` is essentially one-sided Lipschitz, two Filippov solutions on
`[t₀, t₁]` that agree at `t₀` agree on `[t₀, t₁]`.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
Proposition 4. -/
@[blueprint "thm:differentialInclusion-isSolutionOn-eqOn-filippov-of-essOneSidedLipschitzOn"
  (title := "Uniqueness of Filippov solutions")
  (statement := /-- Let $H$ be a finite-dimensional real inner product space with an s-finite
    measure, and $X : H \to H$ locally essentially bounded (\cref{def:isLocallyEssBounded}).
    Assume that every $z \in H$ has a neighborhood on which $X$ is essentially one-sided
    Lipschitz with some constant (\cref{def:essOneSidedLipschitzOn}).  If $x$ and $y$ are
    Filippov solutions of $\dot x = X(x)$ on $[t_0, t_1]$
    (\cref{def:differentialInclusion-filippov},
    \cref{def:differentialInclusion-isSolutionOn}) with $x(t_0) = y(t_0)$, then $x(t) = y(t)$ for
    every $t \in [t_0, t_1]$.

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), Proposition~4. -/)
  (proof := /-- Shrink each neighborhood to its interior.  On it the Filippov map is one-sided
    Lipschitz (\cref{thm:essOneSidedLipschitzOn-setValuedOneSidedLipschitzOn-filippovMap}), and
    forward uniqueness under a local bound
    (\cref{thm:differentialInclusion-isSolutionOn-eqOn-of-locally-oneSidedLipschitz})
    applies. -/)]
theorem IsSolutionOn.eqOn_filippov_of_essOneSidedLipschitzOn [MeasureSpace H]
    [SFinite (volume : Measure H)] {X : H → H} (hX : IsLocallyEssBounded X)
    (hL : ∀ z, ∃ U ∈ 𝓝 z, ∃ L, EssOneSidedLipschitzOn L X U)
    (hx : (filippov X).IsSolutionOn x (Icc t₀ t₁)) (hy : (filippov X).IsSolutionOn y (Icc t₀ t₁))
    (h₀ : x t₀ = y t₀) : EqOn x y (Icc t₀ t₁) := by
  refine hx.eqOn_of_forall_exists_setValuedOneSidedLipschitzOn (fun z => ?_) hy h₀
  obtain ⟨U, hU, L, hUL⟩ := hL z
  refine ⟨interior U, interior_mem_nhds.2 hU, L, ?_⟩
  exact EssOneSidedLipschitzOn.setValuedOneSidedLipschitzOn_filippovMap isOpen_interior hX
    (hUL.mono fun q hq h1 h2 => hq (interior_subset h1) (interior_subset h2))

end DifferentialInclusion
