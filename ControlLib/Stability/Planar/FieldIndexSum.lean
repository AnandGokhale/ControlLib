/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import ControlLib.Stability.Planar.Green
import all ControlLib.Stability.Planar.Green
import all ControlLib.Stability.Planar.WindingIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# The index of a plane field along a closed curve

The winding of `f ∘ γ` around `0` is the sum, over the zeros `p` of `f`, of the winding of `γ`
around `p` times the winding of `f` along a small circle around `p`.
-/

@[expose] public section

open Filter Set Topology MeasureTheory

/-! ### Circles -/

private lemma isC1Curve_circleMap (p : ℂ) (r : ℝ) :
    IsC1Curve (circleMap p r) (fun θ => circleMap 0 r θ * Complex.I) 0 (2 * Real.pi) :=
  ⟨by positivity, (continuous_circleMap p r).continuousOn, fun t _ => hasDerivAt_circleMap p r t,
    ((continuous_circleMap 0 r).mul continuous_const).continuousOn⟩

private lemma circleMap_zero_eq (p : ℂ) (r : ℝ) :
    circleMap p r 0 = circleMap p r (2 * Real.pi) := by
  simpa using ((periodic_circleMap p r) 0).symm

private lemma windingIntegral_circleMap {p q : ℂ} {r : ℝ} (hq : q ∈ Metric.ball p r) :
    windingIntegral (circleMap p r) (fun θ => circleMap 0 r θ * Complex.I) 0 (2 * Real.pi) q =
      2 * Real.pi * Complex.I := by
  rw [← circleIntegral.integral_sub_inv_of_mem_ball hq, circleIntegral, windingIntegral]
  simp [div_eq_mul_inv]

private lemma windingIntegral_circleMap_eq_zero {p q : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hq : q ∉ Metric.closedBall p r) :
    windingIntegral (circleMap p r) (fun θ => circleMap 0 r θ * Complex.I) 0 (2 * Real.pi) q =
      0 :=
  (isC1Curve_circleMap p r).windingIntegral_eq_zero (circleMap_zero_eq p r) (c := p) (R := r)
    (fun t _ => by simp [abs_of_nonneg hr]) (by simpa [dist_eq_norm] using hq)

/-! ### The form `d arg f` -/

/-- The field whose flux form is `d arg f`. -/
private noncomputable def argField (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ⟨(fderiv ℝ f z Complex.I / f z).im, -(fderiv ℝ f z 1 / f z).im⟩

/-- The flux form of `argField f` is `d arg f`: on a velocity `u` it is the rate of change of
`arg f`. -/
private lemma flux_argField (f : ℂ → ℂ) (z u : ℂ) :
    (argField f z).re * u.im - (argField f z).im * u.re = (fderiv ℝ f z u / f z).im := by
  rw [apply_eq_re_mul_add_im_mul _ u, add_div, mul_div_assoc, mul_div_assoc, Complex.add_im,
    Complex.im_ofReal_mul, Complex.im_ofReal_mul, argField]
  ring

private lemma contDiffAt_argField {f : ℂ → ℂ} (hf : ContDiff ℝ 2 f) {q : ℂ} (hq : f q ≠ 0) :
    ContDiffAt ℝ 1 (argField f) q := by
  have hD (v : ℂ) : ContDiffAt ℝ 1 (fun z => (fderiv ℝ f z v / f z).im) q := by
    have hquot : ContDiffAt ℝ 1 (fun z => fderiv ℝ f z v / f z) q :=
      ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).contDiffAt.mul
        ((hf.contDiffAt.of_le (by norm_num)).inv hq)
    exact Complex.imCLM.contDiff.contDiffAt.comp q hquot
  have : argField f = fun z => ((fderiv ℝ f z Complex.I / f z).im : ℂ) +
      ((-(fderiv ℝ f z 1 / f z).im : ℝ) : ℂ) * Complex.I :=
    funext fun z => Complex.mk_eq_add_mul_I _ _
  rw [this]
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp q (hD _)).add
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp q (hD _).neg).mul contDiffAt_const)

/-- `d arg f` is closed. -/
private lemma complexDivergence_argField {f : ℂ → ℂ} (hf : ContDiff ℝ 2 f) {q : ℂ} (hq : f q ≠ 0) :
    complexDivergence (argField f) q = 0 := by
  /- Let `D` and `D²` be the first and second derivatives of `f` at `q`. The derivative of
  `z ↦ fderiv f z w / f z` in the direction `v` is `(D² v w · f q - D w · D v) / f q ^ 2`. The
  divergence of `argField f` is the imaginary part of this expression for `(v, w) = (1, i)` minus
  that for `(v, w) = (i, 1)`, and the two agree because `D²` is symmetric. -/
  have hline (v : ℂ) : HasDerivAt (fun s : ℝ => q + (s : ℂ) * v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const v).const_add q
  have along_line {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℂ → E}
      (hk : DifferentiableAt ℝ k q) (v : ℂ) :
      HasDerivAt (fun s : ℝ => k (q + (s : ℂ) * v)) (fderiv ℝ k q v) 0 :=
    hk.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hline v) (by simp)
  have hf2 : DifferentiableAt ℝ (fderiv ℝ f) q :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) q
  have hquot (v w : ℂ) : HasDerivAt
      (fun s : ℝ => (fderiv ℝ f (q + (s : ℂ) * v) w / f (q + (s : ℂ) * v)).im)
      (((fderiv ℝ (fderiv ℝ f) q v w * f q - fderiv ℝ f q w * fderiv ℝ f q v) / f q ^ 2).im) 0 := by
    have hnum : HasDerivAt (fun s : ℝ => fderiv ℝ f (q + (s : ℂ) * v) w)
        (fderiv ℝ (fderiv ℝ f) q v w) 0 :=
      (ContinuousLinearMap.apply ℝ ℂ w).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (along_line hf2 v)
    have hdiv := hnum.div (along_line (hf.differentiable (by norm_num) q) v) (by simpa using hq)
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at hdiv
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hdiv
  have harg := along_line ((contDiffAt_argField hf hq).differentiableAt one_ne_zero)
  have hre : (fderiv ℝ (argField f) q 1).re = _ :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (harg 1)).unique (hquot 1 Complex.I)
  have him : (fderiv ℝ (argField f) q Complex.I).im = _ :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (harg Complex.I)).unique
      (hquot Complex.I 1).neg
  have hsymm : fderiv ℝ (fderiv ℝ f) q 1 Complex.I = fderiv ℝ (fderiv ℝ f) q Complex.I 1 :=
    (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq 1 Complex.I
  rw [complexDivergence, hre, him, hsymm, mul_comm (fderiv ℝ f q Complex.I)]
  exact add_neg_cancel _

namespace IsC1Curve

variable {γ γ' : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ}

/-- The image of a curve under a `C¹` map. -/
private lemma comp_contDiffAt (h : IsC1Curve γ γ' a b)
    (hf : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 f (γ t)) :
    IsC1Curve (fun t => f (γ t)) (fun t => fderiv ℝ f (γ t) (γ' t)) a b where
  le := h.le
  continuousOn t ht := (hf t ht).continuousAt.comp_continuousWithinAt (h.continuousOn t ht)
  hasDerivAt t ht := ((hf t (Ioo_subset_Icc_self ht)).differentiableAt
    one_ne_zero).hasFDerivAt.comp_hasDerivAt t (h.hasDerivAt t ht)
  continuousOn_deriv t ht := (((hf t ht).fderiv_right (m := 0)
    (by norm_num)).continuousAt.comp_continuousWithinAt (h.continuousOn t ht)).clm_apply
      (h.continuousOn_deriv t ht)

/-- The curve together with the points it winds around is compact. -/
private lemma isCompact_image_union (h : IsC1Curve γ γ' a b) (hc : γ a = γ b) :
    IsCompact (γ '' Icc a b ∪ {q | (windingIntegral γ γ' a b q).im ≠ 0}) := by
  -- the set is closed, because the winding integral is locally constant off the curve, and it lies
  -- in any disc that contains the curve, because the curve does not wind around points outside
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn h.continuousOn
  refine (isCompact_closedBall (0 : ℂ) B).of_isClosed_subset ?_ ?_
  · refine isOpen_compl_iff.1 (Metric.isOpen_iff.2 fun q hq => ?_)
    simp only [mem_compl_iff, mem_union, mem_ofPred_eq, not_or, not_not] at hq
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 h.isClosed_image.isOpen_compl q hq.1
    refine ⟨ρ, hρ, fun z hz => ?_⟩
    simp only [mem_compl_iff, mem_union, mem_ofPred_eq, not_or, not_not]
    exact ⟨hball hz, h.windingIntegral_eq_of_ball hc (disjoint_left.2 hball) hz ▸ hq.2⟩
  · rintro q (⟨t, ht, rfl⟩ | hq)
    · simpa using hB t ht
    · by_contra hqB
      exact hq (by simp [h.windingIntegral_eq_zero hc (c := 0) (R := B) (q := q) (by simpa using hB)
        (by simpa using hqB)])

/-- **The index along a closed curve is a sum over the zeros it winds around.** The closed discs
`closedBall p r`, `p ∈ Z`, are disjoint from each other and from the curve. -/
@[blueprint "thm:isC1Curve-im-windingIntegral-comp-eq-sum"
  (title := "Turning of a field along a closed curve")
  (statement := /-- Let $\gamma : [a, b] \to \mathbb{C}$ be a closed $C^1$ curve
    (\cref{def:isC1Curve}) and let $f : \mathbb{C} \to \mathbb{C}$ be continuously differentiable
    and nonzero on $\gamma$. Let the finite set $Z$ contain every zero of $f$ around which $\gamma$
    winds, and let $\gamma$ wind around every point of $Z$. Let $r > 0$ be such that the closed
    discs of radius $r$ around the points of $Z$ are disjoint from each other and from $\gamma$,
    and let $c_p$ be the circle of radius $r$ around $p$, traversed once counterclockwise. Then
    \[
      \operatorname{Im} W(f \circ \gamma, 0) = \frac{1}{2\pi} \sum_{p \in Z}
        \operatorname{Im} W(\gamma, p)\, \operatorname{Im} W(f \circ c_p, 0),
    \]
    with the winding integral $W$ of \cref{def:windingIntegral}. -/)
  (proof := /-- Replace $f$ by a smooth field so close to it that no winding changes. The turning
    of $f$ along a curve is the flux of a field whose divergence is zero wherever $f \neq 0$. Apply
    \cref{thm:isC1Curve-integral-flux-eq} to $\gamma$ and to each circle $c_p$: only the discs
    contribute, and on each disc the winding integral of $\gamma$ is constant. -/)]
theorem im_windingIntegral_comp_eq_sum
    (h : IsC1Curve γ γ' a b)
    (hc : γ a = γ b)
    (hf : ContDiff ℝ 1 f)
    (h0 : ∀ t ∈ Icc a b, f (γ t) ≠ 0)
    {Z : Finset ℂ}
    {r : ℝ}
    (hr : 0 < r)
    (hZγ : ∀ p ∈ Z, Disjoint (Metric.closedBall p r) (γ '' Icc a b))
    (hZd : (Z : Set ℂ).PairwiseDisjoint fun p => Metric.closedBall p r)
    (hZw : ∀ p ∈ Z, (windingIntegral γ γ' a b p).im ≠ 0)
    (hZ : ∀ q ∉ γ '' Icc a b, f q = 0 → (windingIntegral γ γ' a b q).im ≠ 0 → q ∈ Z) :
    (windingIntegral (fun t => f (γ t)) (fun t => fderiv ℝ f (γ t) (γ' t)) a b 0).im =
      ∑ p ∈ Z, (2 * Real.pi)⁻¹ * (windingIntegral γ γ' a b p).im *
        (windingIntegral (fun θ => f (circleMap p r θ))
          (fun θ => fderiv ℝ f (circleMap p r θ) (circleMap 0 r θ * Complex.I))
          0 (2 * Real.pi) 0).im := by
  /- Let `K` consist of the curve and the points it winds around, without the discs of radius
  `r / 2` around the points of `Z`. It is compact, contains `γ` and the circles `c_p` of radius `r`
  around `p ∈ Z`, and `f` has no zero in it. Replace `f` by a smooth `F` so close to `f` that `F`
  has no zero in `K` either and turns as `f` does along curves in `K`. A cut-off near the zeros of
  `F` turns `argField F` into a `C¹` field `g` whose divergence vanishes on `K`. The turning of `f`
  along a curve in `K` is the flux of `g`, so Green's theorem gives
    `2 π · turning along γ   = ∫ div g · Im W(γ, ·)`,
    `2 π · turning along c_p = ∫ div g · Im W(c_p, ·) = 2 π ∫ div g` over the disc around `p`.
  In the first integral only the discs contribute, and `W(γ, ·)` is constant on each of them. -/
  have hwind p (hp : p ∈ Z) q (hq : q ∈ Metric.closedBall p r) :
      windingIntegral γ γ' a b q = windingIntegral γ γ' a b p :=
    h.windingIntegral_eq_of_isPreconnected hc (convex_closedBall p r).isPreconnected (hZγ p hp) hq
      (Metric.mem_closedBall_self hr.le)
  -- Step 1: the compact set `K`, and a lower bound `m` for `f` on it
  set K := (γ '' Icc a b ∪ {q | (windingIntegral γ γ' a b q).im ≠ 0}) \
    ⋃ p ∈ Z, Metric.ball p (r / 2) with hK
  have hKc : IsCompact K := (h.isCompact_image_union hc).diff
    (isOpen_biUnion fun _ _ => Metric.isOpen_ball)
  have hhalf (p : ℂ) : Metric.ball p (r / 2) ⊆ Metric.closedBall p r :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))
  have hγK t (ht : t ∈ Icc a b) : γ t ∈ K := by
    refine ⟨.inl ⟨t, ht, rfl⟩, fun hmem => ?_⟩
    obtain ⟨p, hp, hmem⟩ := mem_iUnion₂.1 hmem
    exact disjoint_left.1 (hZγ p hp) (hhalf p hmem) ⟨t, ht, rfl⟩
  have hcircleK p (hp : p ∈ Z) q (hq : dist q p = r) : q ∈ K := by
    have hq' : q ∈ Metric.closedBall p r := hq.le
    refine ⟨.inr (by rw [mem_ofPred_eq, hwind p hp q hq']; exact hZw p hp), fun hmem => ?_⟩
    obtain ⟨p', hp', hmem⟩ := mem_iUnion₂.1 hmem
    rcases eq_or_ne p' p with rfl | hne
    · rw [Metric.mem_ball, hq] at hmem; linarith
    · exact disjoint_left.1 (hZd hp' hp hne) (hhalf p' hmem) hq'
  have hKf q (hq : q ∈ K) : f q ≠ 0 := by
    intro hfq
    have hqγ : q ∉ γ '' Icc a b := by rintro ⟨t, ht, rfl⟩; exact h0 t ht hfq
    refine hq.2 (mem_biUnion (hZ q hqγ hfq (hq.1.resolve_left hqγ)) ?_)
    exact Metric.mem_ball_self (by linarith)
  obtain ⟨m, hm, hmK⟩ : ∃ m > 0, ∀ q ∈ K, m ≤ ‖f q‖ := by
    obtain ⟨q₀, hq₀, hmin⟩ := hKc.exists_isMinOn ⟨γ a, hγK a (left_mem_Icc.2 h.le)⟩
      hf.continuous.norm.continuousOn
    exact ⟨‖f q₀‖, norm_pos_iff.2 (hKf q₀ hq₀), fun q hq => hmin hq⟩
  -- Step 2: a smooth field `F` with `‖F - f‖ < m / 2`, so that `‖F‖ > m / 2` on `K`
  obtain ⟨F, hF, hFf, -⟩ := hf.continuous.exists_contDiff_approx (ε := fun _ => m / 2) 2
    continuous_const fun _ => by positivity
  have hF2 : ContDiff ℝ 2 F := hF
  have hF1 : ContDiff ℝ 1 F := hF2.of_le (by norm_num)
  have hFf' q : ‖F q - f q‖ < m / 2 := by rw [← dist_eq_norm]; exact hFf q
  have hFK q (hq : q ∈ K) : m / 2 < ‖F q‖ := by
    have := norm_sub_norm_le (f q) (F q)
    rw [norm_sub_rev] at this
    linarith [hFf' q, hmK q hq]
  -- Step 3: a `C¹` field `g` on the whole plane that equals `argField F` near `K`
  obtain ⟨g, hg, hg_eq⟩ : ∃ g : ℂ → ℂ, ContDiff ℝ 1 g ∧
      ∀ q, m / 2 < ‖F q‖ → g =ᶠ[𝓝 q] argField F := by
    -- the cut-off `χ` is zero where `‖F‖ ^ 2 ≤ m ^ 2 / 8` and one where `‖F‖ ^ 2 ≥ m ^ 2 / 4`
    set χ : ℂ → ℝ := fun z => Real.smoothTransition (‖F z‖ ^ 2 / (m ^ 2 / 8) - 1) with hχ
    refine ⟨fun z => χ z • argField F z, contDiff_iff_contDiffAt.2 fun q => ?_, fun q hq => ?_⟩
    · by_cases hq : F q = 0
      · have hcont : ContinuousAt (fun z => ‖F z‖ ^ 2 / (m ^ 2 / 8)) q := by
          have := hF1.continuous; fun_prop
        refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
        filter_upwards [hcont.eventually_lt continuousAt_const
          (show ‖F q‖ ^ 2 / (m ^ 2 / 8) < 1 by simp [hq])] with z hz
        simp [show χ z = 0 from Real.smoothTransition.zero_of_nonpos (by linarith)]
      · exact (Real.smoothTransition.contDiff.comp
          (((hF1.norm_sq ℝ).div_const _).sub contDiff_const)).contDiffAt.smul
            (contDiffAt_argField hF2 hq)
    · filter_upwards [continuousAt_const.eventually_lt hF1.continuous.norm.continuousAt hq]
        with z hz
      have hχz : χ z = 1 := by
        have : 2 ≤ ‖F z‖ ^ 2 / (m ^ 2 / 8) := by
          rw [le_div_iff₀ (by positivity)]; nlinarith
        exact Real.smoothTransition.one_of_one_le (by linarith)
      simp [hχz]
  have hdiv q (hq : q ∈ K) : complexDivergence g q = 0 := by
    have hFq := hFK q hq
    rw [complexDivergence, (hg_eq q hFq).fderiv_eq]
    exact complexDivergence_argField hF2 (norm_pos_iff.1 (by linarith))
  -- Step 4: the turning of `f` along a curve in `K` is the flux of `g` through the curve
  have hflux {κ κ' : ℝ → ℂ} {c d : ℝ} (hκ : IsC1Curve κ κ' c d) (hκc : κ c = κ d)
      (hκK : ∀ t ∈ Icc c d, κ t ∈ K) :
      (windingIntegral (fun t => f (κ t)) (fun t => fderiv ℝ f (κ t) (κ' t)) c d 0).im =
        (2 * Real.pi)⁻¹ * ∫ q, complexDivergence g q * (windingIntegral κ κ' c d q).im := by
    have hCF := hκ.comp_contDiffAt (f := F) fun t _ => hF1.contDiffAt
    have hFf_turn := hCF.integral_div_eq_of_norm_sub_lt
      (hκ.comp_contDiffAt fun t _ => hf.contDiffAt) (by rw [hκc]) (by rw [hκc])
      fun t ht => by linarith [hFf' (κ t), hmK _ (hκK t ht)]
    calc (windingIntegral (fun t => f (κ t)) (fun t => fderiv ℝ f (κ t) (κ' t)) c d 0).im
        = (∫ t in c..d, fderiv ℝ F (κ t) (κ' t) / F (κ t)).im := by
          simp only [windingIntegral, sub_zero, hFf_turn]
      _ = ∫ t in c..d, (fderiv ℝ F (κ t) (κ' t) / F (κ t)).im :=
          (intervalIntegral.intervalIntegral_im (hCF.intervalIntegrable_div fun t ht =>
            norm_pos_iff.1 (by linarith [hFK _ (hκK t ht)]))).symm
      _ = ∫ t in c..d, ((g (κ t)).re * (κ' t).im - (g (κ t)).im * (κ' t).re) := by
          refine intervalIntegral.integral_congr fun t ht => ?_
          rw [uIcc_of_le hκ.le] at ht
          simp only [(hg_eq _ (hFK _ (hκK t ht))).eq_of_nhds, flux_argField]
      _ = (2 * Real.pi)⁻¹ * ∫ q, complexDivergence g q * (windingIntegral κ κ' c d q).im :=
          hκ.integral_flux_eq hκc hg
  -- Step 5: the turning of `f` along `c_p` is the integral of `div g` over the disc around `p`
  have hcirc p (hp : p ∈ Z) : (windingIntegral (fun θ => f (circleMap p r θ))
      (fun θ => fderiv ℝ f (circleMap p r θ) (circleMap 0 r θ * Complex.I))
        0 (2 * Real.pi) 0).im = ∫ q, (Metric.ball p r).indicator (complexDivergence g) q := by
    rw [hflux (isC1Curve_circleMap p r) (circleMap_zero_eq p r) fun θ _ =>
      hcircleK p hp _ (by simp [dist_eq_norm, abs_of_pos hr]), ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun q => ?_)
    simp only
    -- the circle winds once around the points inside it and not around those outside, and on the
    -- circle itself `div g` vanishes
    rcases lt_trichotomy (dist q p) r with hq | hq | hq
    · rw [windingIntegral_circleMap hq, indicator_of_mem (by exact hq)]
      simp
      field_simp
    · rw [hdiv q (hcircleK p hp q hq), indicator_of_notMem (by simp [hq])]
      simp
    · rw [windingIntegral_circleMap_eq_zero hr.le (by simpa using hq),
        indicator_of_notMem (by simpa using hq.le)]
      simp
  -- Step 6: in the integral for `γ` only the discs contribute
  have hdiscs q : complexDivergence g q * (windingIntegral γ γ' a b q).im =
      ∑ p ∈ Z, (windingIntegral γ γ' a b p).im *
        (Metric.ball p r).indicator (complexDivergence g) q := by
    by_cases hq : ∃ p ∈ Z, q ∈ Metric.ball p r
    · obtain ⟨p, hp, hq⟩ := hq
      rw [Finset.sum_eq_single_of_mem p hp fun p' hp' hne => ?_, indicator_of_mem hq,
        hwind p hp q (Metric.ball_subset_closedBall hq), mul_comm]
      rw [indicator_of_notMem fun hq' => disjoint_left.1 (hZd hp' hp hne)
        (Metric.ball_subset_closedBall hq') (Metric.ball_subset_closedBall hq), mul_zero]
    · push Not at hq
      rw [Finset.sum_eq_zero fun p hp => by rw [indicator_of_notMem (hq p hp), mul_zero]]
      by_cases hqw : (windingIntegral γ γ' a b q).im = 0
      · rw [hqw, mul_zero]
      · have hqK : q ∈ K := ⟨.inr hqw, fun hmem => by
          obtain ⟨p, hp, hmem⟩ := mem_iUnion₂.1 hmem
          exact hq p hp (Metric.ball_subset_ball (by linarith) hmem)⟩
        rw [hdiv q hqK, zero_mul]
  have hint p : Integrable ((Metric.ball p r).indicator (complexDivergence g)) :=
    (integrable_indicator_iff measurableSet_ball).2
      (((continuous_complexDivergence hg).continuousOn.integrableOn_compact
        (isCompact_closedBall p r)).mono_set Metric.ball_subset_closedBall)
  -- integrate over the plane, disc by disc
  rw [hflux h hc hγK]
  simp only [hdiscs]
  rw [integral_finsetSum _ fun p _ => (hint p).const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [hcirc p hp, integral_const_mul, mul_assoc]

end IsC1Curve
