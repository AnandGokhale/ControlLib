/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import ControlLib.Stability.Planar.WindingIntegral
import all ControlLib.Stability.Planar.WindingIntegral
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Prod
public import Architect

/-!
# Green's theorem for closed plane curves that may cross themselves
-/

@[expose] public section

open Filter Set Topology MeasureTheory
open scoped ComplexConjugate

/-- The divergence of a field on `ℂ`. -/
@[blueprint "def:complexDivergence"
  (title := "Divergence in the complex plane")
  (statement := /-- For $g = g_1 + i g_2 : \mathbb{C} \to \mathbb{C}$, written in the coordinates
    $q = q_1 + i q_2$, the divergence at $q$ is
    $\partial g_1 / \partial q_1 + \partial g_2 / \partial q_2$. It equals
    $\operatorname{div} g(q)$ of \cref{def:divergence}. -/)]
noncomputable def complexDivergence
    (g : ℂ → ℂ)
    (q : ℂ) : ℝ :=
  (fderiv ℝ g q 1).re + (fderiv ℝ g q Complex.I).im

/-- The cross product of two vectors of the plane. -/
private def cross (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

@[fun_prop]
private lemma continuous_cross {X : Type*} [TopologicalSpace X] {u v : X → ℂ} (hu : Continuous u)
    (hv : Continuous v) : Continuous fun x => cross (u x) (v x) := by
  unfold cross
  fun_prop

/-- The product rule for the cross product. -/
private lemma hasDerivAt_cross {u v : ℝ → ℂ} {u' v' : ℂ} {t : ℝ} (hu : HasDerivAt u u' t)
    (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s => cross (u s) (v s)) (cross u' (v t) + cross (u t) v') t := by
  have hre {w : ℝ → ℂ} {w' : ℂ} (hw : HasDerivAt w w' t) : HasDerivAt (fun s => (w s).re) w'.re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hw
  have him {w : ℝ → ℂ} {w' : ℂ} (hw : HasDerivAt w w' t) : HasDerivAt (fun s => (w s).im) w'.im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hw
  refine (((hre hu).mul (him hv)).sub ((him hu).mul (hre hv))).congr_deriv ?_
  simp only [cross]
  ring

private lemma continuous_complexDivergence {g : ℂ → ℂ} (hg : ContDiff ℝ 1 g) :
    Continuous (complexDivergence g) := by
  have := hg.continuous_fderiv one_ne_zero
  unfold complexDivergence
  fun_prop

/-- A real linear map of the plane is determined by its values at `1` and `i`. -/
private lemma apply_eq_re_mul_add_im_mul (M : ℂ →L[ℝ] ℂ) (z : ℂ) :
    M z = z.re * M 1 + z.im * M Complex.I := by
  rw [← Complex.real_smul, ← Complex.real_smul, ← map_smul, ← map_smul, ← map_add]
  congr 1
  apply Complex.ext <;> simp

/-- The trace identity `M u × v + u × M v = (tr M) (u × v)`. -/
private lemma cross_fderiv_add (g : ℂ → ℂ) (q u v : ℂ) :
    cross (fderiv ℝ g q u) v + cross u (fderiv ℝ g q v) = complexDivergence g q * cross u v := by
  -- write `u` and `v` in the basis `1, i` and expand
  rw [apply_eq_re_mul_add_im_mul _ u, apply_eq_re_mul_add_im_mul _ v]
  simp only [cross, complexDivergence, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul]
  ring

private lemma integral_swap_of_continuous {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f))
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    ∫ x in a..b, ∫ y in c..d, f x y = ∫ y in c..d, ∫ x in a..b, f x y := by
  simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  refine integral_integral_swap ?_
  rw [Measure.prod_restrict]
  exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

namespace IsC1Curve

variable {γ γ' : ℝ → ℂ} {a b : ℝ} {g : ℂ → ℂ}

/-- Averaged over the points of a ray, the flux of `g` through a closed curve is minus the integral
of the divergence swept by the ray. -/
private lemma integral_ray (h : IsC1Curve γ γ' a b) (hγ : Continuous γ) (hγ' : Continuous γ')
    (hc : γ a = γ b) (hg : ContDiff ℝ 1 g) {R : ℝ} (hR : 0 < R) {e : ℂ}
    (hfar : ∀ t, g (γ t + (R : ℂ) * e) = 0) :
    ∫ s in 0..R, ∫ t in a..b, complexDivergence g (γ t + (s : ℂ) * e) * cross e (γ' t) =
      -∫ t in a..b, cross (g (γ t)) (γ' t) := by
  /- Write `D` for the derivative of `g` at `γ t + s e`. By the trace identity
  `div g · (e × γ') = D e × γ' + e × D γ'`. The second term is the `t`-derivative of
  `e × g (γ t + s e)`, so it integrates to zero over the closed curve. The first term is the
  `s`-derivative of `g (γ t + s e) × γ' t`, so along the ray it integrates to `-g (γ t) × γ' t`,
  because `g` vanishes at the far end of the ray. -/
  have hg0 := hg.continuous
  have hDg := hg.continuous_fderiv one_ne_zero
  have hgd q := (hg.differentiable one_ne_zero q).hasFDerivAt
  have hclosed (s : ℝ) : ∫ t in a..b, cross e (fderiv ℝ g (γ t + (s : ℂ) * e) (γ' t)) = 0 := by
    have hd t (ht : t ∈ Ioo a b) : HasDerivAt (fun t => cross e (g (γ t + (s : ℂ) * e)))
        (cross e (fderiv ℝ g (γ t + (s : ℂ) * e) (γ' t))) t := by
      simpa [cross] using hasDerivAt_cross (hasDerivAt_const t e)
        ((hgd _).comp_hasDerivAt t ((h.hasDerivAt t ht).add_const ((s : ℂ) * e)))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h.le
      (Continuous.continuousOn (by fun_prop)) hd (Continuous.intervalIntegrable (by fun_prop) _ _),
      hc, sub_self]
  have hray t : ∫ s in 0..R, cross (fderiv ℝ g (γ t + (s : ℂ) * e) e) (γ' t) =
      -cross (g (γ t)) (γ' t) := by
    have hd (s : ℝ) : HasDerivAt (fun s : ℝ => cross (g (γ t + (s : ℂ) * e)) (γ' t))
        (cross (fderiv ℝ g (γ t + (s : ℂ) * e) e) (γ' t)) s := by
      have hline : HasDerivAt (fun s : ℝ => γ t + (s : ℂ) * e) e s := by
        simpa using ((hasDerivAt_id s).ofReal_comp.mul_const e).const_add (γ t)
      simpa [cross] using hasDerivAt_cross ((hgd _).comp_hasDerivAt s hline)
        (hasDerivAt_const s (γ' t))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
      (Continuous.intervalIntegrable (by fun_prop) _ _), hfar]
    simp [cross]
  calc ∫ s in 0..R, ∫ t in a..b, complexDivergence g (γ t + (s : ℂ) * e) * cross e (γ' t)
      = ∫ s in 0..R, ∫ t in a..b, cross (fderiv ℝ g (γ t + (s : ℂ) * e) e) (γ' t) := by
        refine intervalIntegral.integral_congr fun s _ => ?_
        simp only [← cross_fderiv_add]
        rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _), hclosed, add_zero]
    _ = ∫ t in a..b, ∫ s in 0..R, cross (fderiv ℝ g (γ t + (s : ℂ) * e) e) (γ' t) :=
        integral_swap_of_continuous (by fun_prop) hR.le h.le
    _ = -∫ t in a..b, cross (g (γ t)) (γ' t) := by
        simp only [hray, intervalIntegral.integral_neg]

/-- Green's theorem for a curve with globally continuous, bounded data. -/
private lemma integral_cross_of_continuous (h : IsC1Curve γ γ' a b) (hγ : Continuous γ)
    (hγ' : Continuous γ') {B : ℝ} (hB : ∀ t, ‖γ t‖ ≤ B) (hc : γ a = γ b) (hg : ContDiff ℝ 1 g)
    (hgs : HasCompactSupport g) :
    ∫ t in a..b, cross (g (γ t)) (γ' t) =
      (2 * Real.pi)⁻¹ * ∫ q, complexDivergence g q * (windingIntegral γ γ' a b q).im := by
  /- The right side is the integral over `q` and `t` of `H (t, q) = div g q · γ' t / (γ t - q)`. For
  fixed `t` use polar coordinates `q = γ t + s e` with `e = (cos θ, sin θ)`: since
  `1 / (γ t - q) = - conj e / s`, the Jacobian `s` cancels the singularity, and `H` becomes `-F`
  with `F = div g (γ t + s e) · γ' t · conj e`, whose imaginary part is
  `div g (γ t + s e) · (e × γ' t)`. Integrate this over `s` and `t` first: by `integral_ray` every
  direction `θ` contributes the same amount, minus the flux of `g` through the curve. The
  directions fill an interval of length `2 π`. -/
  have hD := continuous_complexDivergence hg
  set e : ℝ → ℂ := fun θ => Real.cos θ + Real.sin θ * Complex.I with he
  have hec : Continuous e := by rw [he]; fun_prop
  have hen θ : ‖e θ‖ = 1 := by simp [he]
  -- beyond the radius `R` the rays have left the support of `g`
  obtain ⟨R, hR, hgR, hDR⟩ : ∃ R : ℝ, 0 < R ∧
      (∀ t s θ : ℝ, R ≤ s → g (γ t + (s : ℂ) * e θ) = 0) ∧
      ∀ t s θ : ℝ, R ≤ s → complexDivergence g (γ t + (s : ℂ) * e θ) = 0 := by
    obtain ⟨R₀, hR₀⟩ := hgs.isCompact.isBounded.exists_norm_le
    have hB0 := (norm_nonneg _).trans (hB 0)
    have hout (t s θ : ℝ) (hs : B + |R₀| + 1 ≤ s) : γ t + (s : ℂ) * e θ ∉ tsupport g := by
      intro hmem
      have hs_le : s ≤ ‖γ t + (s : ℂ) * e θ‖ + ‖γ t‖ := by
        have := norm_sub_le (γ t + (s : ℂ) * e θ) (γ t)
        rwa [add_sub_cancel_left, norm_mul, hen, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by linarith [abs_nonneg R₀])] at this
      linarith [hB t, hR₀ _ hmem, le_abs_self R₀]
    refine ⟨B + |R₀| + 1, by positivity, fun t s θ hs => image_eq_zero_of_notMem_tsupport
      (hout t s θ hs), fun t s θ hs => ?_⟩
    have : fderiv ℝ g (γ t + (s : ℂ) * e θ) = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm => hout t s θ hs (tsupport_fderiv_subset ℝ hm)
    simp [complexDivergence, this]
  -- the integrand `F (t, (s, θ))` in polar coordinates centred at `γ t`; it is continuous and
  -- vanishes for `s ≥ R`, hence integrable
  set F : ℝ × (ℝ × ℝ) → ℂ := fun x =>
    (complexDivergence g (γ x.1 + (x.2.1 : ℂ) * e x.2.2) : ℂ) * (γ' x.1 * conj (e x.2.2)) with hF
  have hFc : Continuous F := by rw [hF]; fun_prop
  have hFim x : (F x).im =
      complexDivergence g (γ x.1 + (x.2.1 : ℂ) * e x.2.2) * cross (e x.2.2) (γ' x.1) := by
    rw [hF, Complex.im_ofReal_mul, Complex.mul_im, Complex.conj_re, Complex.conj_im, cross]
    ring
  set μ := (volume : Measure ℝ).restrict (Ioc a b) with hμ
  set ν := (volume : Measure (ℝ × ℝ)).restrict polarCoord.target with hν
  have hFint : Integrable F (μ.prod ν) := by
    rw [hμ, hν, Measure.prod_restrict]
    have hbox : IntegrableOn F (Icc a b ×ˢ (Icc 0 R ×ˢ Icc (-Real.pi) Real.pi))
        ((volume : Measure ℝ).prod volume) :=
      hFc.continuousOn.integrableOn_compact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
    refine hbox.of_forall_sdiff_eq_zero
      (measurableSet_Ioc.prod polarCoord.open_target.measurableSet) fun x hx => ?_
    have hs : R ≤ x.2.1 := by
      by_contra! hlt
      exact hx.2 ⟨Ioc_subset_Icc_self hx.1.1, ⟨(show 0 < x.2.1 from hx.1.2.1).le, hlt.le⟩,
        Ioo_subset_Icc_self hx.1.2.2⟩
    simp [hF, hDR _ _ _ hs]
  -- the integrand `H (t, q)` in the coordinates of the plane, and the change of variables
  set H : ℝ × ℂ → ℂ := fun x => (complexDivergence g x.2 : ℂ) * (γ' x.1 / (γ x.1 - x.2)) with hH
  have hpol t (p : ℝ × ℝ) (hp : p ∈ polarCoord.target) :
      (p.1 : ℂ) * H (t, γ t + Complex.polarCoord.symm p) = -F (t, p) := by
    have hp1 : (p.1 : ℂ) ≠ 0 := by exact_mod_cast (show 0 < p.1 from hp.1).ne'
    have he0 : e p.2 ≠ 0 := norm_pos_iff.1 (by rw [hen]; exact one_pos)
    have hconj : conj (e p.2) = (e p.2)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [Complex.conj_mul', hen]; simp)
    rw [hH, hF]
    simp only
    rw [Complex.polarCoord_symm_apply, hconj,
      show (Real.cos p.2 : ℂ) + Real.sin p.2 * Complex.I = e p.2 from rfl, sub_add_cancel_left]
    field_simp
  have hinner t : ∫ q, H (t, q) = -∫ p, F (t, p) ∂ν := by
    rw [← integral_add_left_eq_self _ (γ t), ← Complex.integral_comp_polarCoord_symm,
      ← integral_neg]
    refine setIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp => ?_
    rw [← hpol t p hp, Complex.real_smul]
  -- `H` is integrable because the same change of variables turns `∫ ‖H‖` into `∫ ‖F‖`
  have hHint : Integrable H (μ.prod volume) := by
    have hHm : Measurable H := by
      have := hD.measurable
      have := hγ.measurable
      have := hγ'.measurable
      rw [hH]; fun_prop
    refine ⟨hHm.aestronglyMeasurable, ?_⟩
    have hfin := hFint.2
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hFc.measurable.eNorm.aemeasurable] at hfin
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hHm.eNorm.aemeasurable]
    refine (lintegral_congr fun t => ?_).trans_lt hfin
    rw [← lintegral_add_left_eq_self _ (γ t), ← Complex.lintegral_comp_polarCoord_symm]
    refine setLIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp => ?_
    have hjac : ENNReal.ofReal p.1 = ‖(p.1 : ℂ)‖ₑ := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (show 0 < p.1 from hp.1).le]
    rw [smul_eq_mul, ← eNorm_neg (F (t, p)), ← hpol t p hp, hjac]
    exact (eNorm_mul _ _).symm
  have hW q : ∫ t, H (t, q) ∂μ = complexDivergence g q * windingIntegral γ γ' a b q := by
    rw [windingIntegral, intervalIntegral.integral_of_le h.le, ← integral_const_mul]
  -- every direction contributes minus the flux
  have hdirection θ : ∫ s in Ioi (0 : ℝ), ∫ t, (F (t, (s, θ))).im ∂μ =
      -∫ t in a..b, cross (g (γ t)) (γ' t) := by
    rw [← h.integral_ray hγ hγ' hc hg hR (e := e θ) fun t => hgR t R θ le_rfl,
      intervalIntegral.integral_of_le hR.le]
    simp only [hFim, hμ, intervalIntegral.integral_of_le h.le]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
      fun s hs => ?_
    simp [hDR _ _ _ (not_lt.1 fun hlt => hs.2 ⟨hs.1, hlt.le⟩)]
  have hpolar : ∫ x, (F x).im ∂μ.prod ν =
      ∫ θ in Ioo (-Real.pi) Real.pi, ∫ s in Ioi (0 : ℝ), ∫ t, (F (t, (s, θ))).im ∂μ := by
    have hFint' : Integrable (fun x => (F x).im) (μ.prod ν) := hFint.im
    have hν' : ν = ((volume : Measure ℝ).restrict (Ioi 0)).prod
        (volume.restrict (Ioo (-Real.pi) Real.pi)) := by
      rw [hν, Measure.prod_restrict]; rfl
    have hFint'' := hFint'.integral_prod_right
    rw [integral_prod_symm _ hFint']
    rw [hν'] at hFint'' ⊢
    exact integral_prod_symm _ hFint''
  -- exchange the integrals over `t` and `q`, pass to polar coordinates, and sum over the directions
  have htotal := calc ∫ q, complexDivergence g q * (windingIntegral γ γ' a b q).im
      = ∫ q, (∫ t, H (t, q) ∂μ).im := by simp only [hW, Complex.im_ofReal_mul]
    _ = (∫ q, ∫ t, H (t, q) ∂μ).im := integral_im hHint.integral_prod_right
    _ = (∫ t, (∫ q, H (t, q)) ∂μ).im := by
        rw [integral_integral_swap (f := fun t q => H (t, q)) hHint]
    _ = -(∫ x, F x ∂μ.prod ν).im := by
        simp only [hinner, integral_neg, Complex.neg_im, integral_prod _ hFint]
    _ = -∫ x, (F x).im ∂μ.prod ν := congrArg Neg.neg (integral_im hFint).symm
    _ = -∫ _ in Ioo (-Real.pi) Real.pi, -∫ t in a..b, cross (g (γ t)) (γ' t) := by
        simp only [hpolar, hdirection]
    _ = 2 * Real.pi * ∫ t in a..b, cross (g (γ t)) (γ' t) := by
        rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos]), smul_eq_mul]
        ring
  rw [htotal, inv_mul_cancel_left₀ (by positivity)]

/-- Green's theorem for a compactly supported field. -/
private lemma integral_flux_eq_of_hasCompactSupport (h : IsC1Curve γ γ' a b) (hc : γ a = γ b)
    (hg : ContDiff ℝ 1 g) (hgs : HasCompactSupport g) :
    ∫ t in a..b, ((g (γ t)).re * (γ' t).im - (g (γ t)).im * (γ' t).re) =
      (2 * Real.pi)⁻¹ * ∫ q, complexDivergence g q * (windingIntegral γ γ' a b q).im := by
  -- extend the curve and its velocity by constants outside `[a, b]`: they become continuous and
  -- bounded on the whole line, and no integral over `[a, b]` changes
  set δ := IccExtend h.le ((Icc a b).domRestrict γ)
  set δ' := IccExtend h.le ((Icc a b).domRestrict γ')
  have hδ : Continuous δ := h.continuousOn.domRestrict.Icc_extend'
  have hδ' : Continuous δ' := h.continuousOn_deriv.domRestrict.Icc_extend'
  have he t (ht : t ∈ Icc a b) : δ t = γ t := IccExtend_of_mem h.le _ ht
  have he' t (ht : t ∈ Icc a b) : δ' t = γ' t := IccExtend_of_mem h.le _ ht
  have hcurve : IsC1Curve δ δ' a b := by
    refine ⟨h.le, hδ.continuousOn, fun t ht => ?_, hδ'.continuousOn⟩
    rw [he' t (Ioo_subset_Icc_self ht)]
    refine (h.hasDerivAt t ht).congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs using he s hs
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn h.continuousOn
  have hwind q : windingIntegral δ δ' a b q = windingIntegral γ γ' a b q :=
    intervalIntegral.integral_congr fun t ht => by
      rw [uIcc_of_le h.le] at ht; simp only [he t ht, he' t ht]
  calc ∫ t in a..b, ((g (γ t)).re * (γ' t).im - (g (γ t)).im * (γ' t).re)
      = ∫ t in a..b, cross (g (δ t)) (δ' t) :=
        intervalIntegral.integral_congr fun t ht => by
          rw [uIcc_of_le h.le] at ht; simp only [he t ht, he' t ht, cross]
    _ = (2 * Real.pi)⁻¹ * ∫ q, complexDivergence g q * (windingIntegral δ δ' a b q).im :=
        hcurve.integral_cross_of_continuous hδ hδ' (fun t => hB _ (projIcc a b h.le t).2)
          (by rw [he a (left_mem_Icc.2 h.le), he b (right_mem_Icc.2 h.le), hc]) hg hgs
    _ = (2 * Real.pi)⁻¹ * ∫ q, complexDivergence g q * (windingIntegral γ γ' a b q).im := by
        simp only [hwind]

/-- **Green's theorem for a closed curve that may cross itself.** The flux of a field through the
curve is the integral of its divergence, each point counted with its winding number. -/
@[blueprint "thm:isC1Curve-integral-flux-eq"
  (title := "Green's theorem for closed curves")
  (statement := /-- Let $\gamma : [a, b] \to \mathbb{C}$ be a closed $C^1$ curve
    (\cref{def:isC1Curve}), possibly crossing itself, and let $g : \mathbb{C} \to \mathbb{C}$ be
    continuously differentiable. Then
    \[
      \int_a^b (g_1 \dot\gamma_2 - g_2 \dot\gamma_1)(\gamma(t))\, dt
        = \frac{1}{2\pi} \int_{\mathbb{C}} \operatorname{div} g(q)\,
          \operatorname{Im} W(\gamma, q)\, dq ,
    \]
    with the divergence of \cref{def:complexDivergence} and the winding integral $W$ of
    \cref{def:windingIntegral}: each point $q$ counts as often as $\gamma$ winds around it. -/)
  (proof := /-- Cut $g$ off outside a disc that contains $\gamma$; outside the disc the winding
    integral is zero. For compactly supported $g$, write the double integral on the right in polar
    coordinates centred at $\gamma(t)$. Along each ray the divergence integrates to $g$ at the
    centre, up to a term that is a derivative in $t$ and vanishes because $\gamma$ is closed. -/)]
theorem integral_flux_eq
    (h : IsC1Curve γ γ' a b)
    (hc : γ a = γ b)
    (hg : ContDiff ℝ 1 g) :
    ∫ t in a..b, ((g (γ t)).re * (γ' t).im - (g (γ t)).im * (γ' t).re) =
      (2 * Real.pi)⁻¹ * ∫ q, complexDivergence g q * (windingIntegral γ γ' a b q).im := by
  -- the disc of radius `B` contains the curve; cut `g` off outside the disc of radius `B + 1`
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn h.continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB a (left_mem_Icc.2 h.le))
  let χ : ContDiffBump (0 : ℂ) := ⟨B + 1, B + 2, by linarith, by linarith⟩
  set gχ : ℂ → ℂ := fun z => χ z • g z with hgχ
  have hgχ_eq q (hq : ‖q‖ < B + 1) : gχ =ᶠ[𝓝 q] g := by
    filter_upwards [χ.eventuallyEq_one_of_mem_ball (x := q) (by simpa using hq)] with z hz
    simp [hgχ, hz]
  -- inside the larger disc nothing changes; outside it the winding integral is zero
  have hdiv q : complexDivergence gχ q * (windingIntegral γ γ' a b q).im =
      complexDivergence g q * (windingIntegral γ γ' a b q).im := by
    by_cases hq : ‖q‖ < B + 1
    · simp only [complexDivergence, (hgχ_eq q hq).fderiv_eq]
    · simp only [h.windingIntegral_eq_zero hc (c := 0) (R := B) (q := q) (by simpa using hB)
        (by rw [sub_zero]; linarith), Complex.zero_im, mul_zero]
  calc ∫ t in a..b, ((g (γ t)).re * (γ' t).im - (g (γ t)).im * (γ' t).re)
      = ∫ t in a..b, ((gχ (γ t)).re * (γ' t).im - (gχ (γ t)).im * (γ' t).re) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_le h.le] at ht
        simp only [(hgχ_eq (γ t) (by linarith [hB t ht])).eq_of_nhds]
    _ = (2 * Real.pi)⁻¹ * ∫ q, complexDivergence gχ q * (windingIntegral γ γ' a b q).im :=
        h.integral_flux_eq_of_hasCompactSupport hc (χ.contDiff.smul hg)
          χ.hasCompactSupport.smul_right
    _ = (2 * Real.pi)⁻¹ * ∫ q, complexDivergence g q * (windingIntegral γ γ' a b q).im := by
        simp only [hdiv]

end IsC1Curve
