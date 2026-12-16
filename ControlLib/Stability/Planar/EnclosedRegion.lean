/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import ControlLib.Stability.Planar.Defs
public import ControlLib.Stability.Planar.FieldIndexSum
public import ControlLib.Stability.Planar.TangentRotation
import all ControlLib.Stability.Planar.FieldIndexSum
import all ControlLib.Stability.Planar.SimpleClosedCurve
import all ControlLib.Stability.Planar.TangentRotation
import all ControlLib.Stability.Planar.WindingIntegral
public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# The region inside a simple closed curve
-/

@[expose] public section

open Filter Set Topology Bornology MeasureTheory

/-! ### Simple closed curves and their inside -/

private lemma ContinuousLinearEquiv.apply_mem_enclosedBy_image {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃L[ℝ] F) {Γ : Set E} {p : E} : e p ∈ enclosedBy (e '' Γ) ↔ p ∈ enclosedBy Γ := by
  -- `e` maps the component of `p` onto the component of `e p`, and both `e` and `e⁻¹` map bounded
  -- sets to bounded sets
  simp only [enclosedBy, mem_ofPred_eq, e.injective.mem_set_image]
  refine and_congr_right fun hp => ?_
  have h := e.toHomeomorph.image_connectedComponentIn (show p ∈ Γᶜ from hp)
  simp only [ContinuousLinearEquiv.coe_toHomeomorph] at h
  rw [← image_compl_eq e.bijective, ← h]
  refine ⟨fun hb => ?_, fun hb => (e : E →L[ℝ] F).lipschitzWith.isBounded_image hb⟩
  simpa [image_image] using (e.symm : F →L[ℝ] E).lipschitzWith.isBounded_image hb

namespace IsSimpleClosedCurve

variable {φ v : ℝ → ℂ} {T : ℝ}

/-- A simple closed curve has an inside. -/
private lemma nonempty_enclosedBy (h : IsSimpleClosedCurve φ v T) :
    (enclosedBy (range φ)).Nonempty := by
  -- the winding integrals around two points beside `φ 0`, one on each side of the curve, differ by
  -- `2 π i`; if nothing were enclosed, both would be zero
  obtain ⟨σ, -, -, hout, -⟩ := h.exists_windingIntegral_eq
  obtain ⟨ε₀, hε₀, hne⟩ := h.exists_forall_ne
  have hε : 0 < ε₀ / 2 := by positivity
  have hsub := h.windingIntegral_sub hne hε (by linarith)
  have hp : φ 0 + (ε₀ / 2 : ℝ) * Complex.I * v 0 ∉ range φ := fun ⟨s, hs⟩ =>
    hne 0 s (ε₀ / 2) hε.ne' (by rw [abs_of_pos hε]; linarith) hs.symm
  have hq : φ 0 - (ε₀ / 2 : ℝ) * Complex.I * v 0 ∉ range φ := fun ⟨s, hs⟩ =>
    hne 0 s (-(ε₀ / 2)) (neg_ne_zero.2 hε.ne') (by rw [abs_neg, abs_of_pos hε]; linarith)
      (by rw [hs]; push_cast; ring)
  by_contra hempty
  have hzero q (hq : q ∉ range φ) : windingIntegral φ v 0 T q = 0 :=
    hout q hq fun hb => hempty ⟨q, hq, hb⟩
  rw [hzero _ hp, hzero _ hq, sub_zero] at hsub
  exact Complex.two_pi_I_ne_zero hsub.symm

/-- A simple closed curve winds once around the points inside it, not at all around the others, and
its velocity turns once the same way. -/
private lemma exists_orientation (h : IsSimpleClosedCurve φ v T) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      (∀ q ∉ range φ, (windingIntegral φ v 0 T q).im =
        (enclosedBy (range φ)).indicator (fun _ => 2 * Real.pi * σ) q) ∧
      ∀ v' : ℝ → ℂ, (∀ t, HasDerivAt v (v' t) t) → Continuous v' →
        (∫ t in 0..T, v' t / v t).im = 2 * Real.pi * σ := by
  obtain ⟨σ, hσ, hin, hout, hw⟩ := h.exists_windingIntegral_eq
  refine ⟨σ, hσ, fun q hq => ?_, fun v' hv' hv'c => ?_⟩
  · by_cases hqe : q ∈ enclosedBy (range φ)
    · rw [hin q hq hqe.2, indicator_of_mem hqe]
      simp
      ring
    · rw [hout q hq fun hb => hqe ⟨hq, hb⟩, indicator_of_notMem hqe, Complex.zero_im]
  · rw [h.im_integral_div_velocity hv' hv'c hw]
    simp
    ring

/-- **A simple closed curve winds once around its inside.** In one direction, `σ = 1` or `σ = -1`,
it winds once around every point it encloses, and it does not wind around the other points. -/
@[blueprint "thm:isSimpleClosedCurve-exists-windingIntegral-eq-indicator"
  (title := "A simple closed curve winds once around its inside")
  (statement := /-- Let $\varphi$ be a simple closed curve with period $T$
    (\cref{def:isSimpleClosedCurve}). There is $\sigma \in \{1, -1\}$ such that, for every
    $q \notin \varphi(\mathbb{R})$, the winding integral (\cref{def:windingIntegral}) of
    $\varphi|_{[0, T]}$ around $q$ is $2 \pi i\, \sigma$ if $\varphi(\mathbb{R})$ encloses $q$
    (\cref{def:enclosedBy}), and $0$ otherwise. -/)
  (proof := /-- The winding integral is constant on each component of the complement of the curve,
    and zero far away, hence zero on the unbounded component. Crossing the curve from right to left
    raises it by $2 \pi i$. Every point off the curve joins, along a normal to the curve, to points
    just beside it, so the winding integral takes only two values, one on each side; one of them is
    zero. -/)]
theorem exists_windingIntegral_eq_indicator
    (h : IsSimpleClosedCurve φ v T) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ q ∉ range φ, windingIntegral φ v 0 T q =
        (enclosedBy (range φ)).indicator (fun _ => σ * (2 * Real.pi * Complex.I)) q := by
  obtain ⟨σ, hσ, hin, hout, -⟩ := h.exists_windingIntegral_eq
  refine ⟨σ, hσ, fun q hq => ?_⟩
  by_cases hqe : q ∈ enclosedBy (range φ)
  · rw [hin q hq hqe.2, indicator_of_mem hqe]
  · rw [hout q hq fun hb => hqe ⟨hq, hb⟩, indicator_of_notMem hqe]

/-- **The tangent of a simple closed curve turns once** (Hopf's Umlaufsatz): the velocity turns as
often as the curve winds around any point it encloses. -/
@[blueprint "thm:isSimpleClosedCurve-im-integral-div-velocity-eq"
  (title := "The tangent of a simple closed curve turns once")
  (statement := /-- Let $\varphi$ be a simple closed curve with period $T$
    (\cref{def:isSimpleClosedCurve}) whose velocity $v$ is continuously differentiable. For every
    point $q$ enclosed by $\varphi(\mathbb{R})$ (\cref{def:enclosedBy}),
    \[
      \operatorname{Im} \int_0^T \frac{\dot v(t)}{v(t)}\, dt = \operatorname{Im} W(\varphi, q),
    \]
    with the winding integral $W$ of \cref{def:windingIntegral}. By
    \cref{thm:isSimpleClosedCurve-exists-windingIntegral-eq-indicator} both sides are $2 \pi$ or
    $-2 \pi$. -/)
  (proof := /-- The chord direction $(\varphi(t) - \varphi(s)) / (t - s)$ extends continuously to
    the velocity at $s = t$ and does not vanish for $0 \le t - s < T$. Deform the diagonal of this
    triangle into its other two sides: the turning of the velocity becomes twice the turning of the
    chords from $\varphi(0)$, which is the winding of $\varphi$ around a point next to
    $\varphi(0)$. -/)]
theorem im_integral_div_velocity_eq
    (h : IsSimpleClosedCurve φ v T)
    {v' : ℝ → ℂ}
    (hv' : ∀ t, HasDerivAt v (v' t) t)
    (hv'c : Continuous v')
    {q : ℂ}
    (hq : q ∈ enclosedBy (range φ)) :
    (∫ t in 0..T, v' t / v t).im = (windingIntegral φ v 0 T q).im := by
  obtain ⟨σ, -, hw, hturn⟩ := h.exists_orientation
  rw [hturn v' hv' hv'c, hw q hq.1, indicator_of_mem hq]

end IsSimpleClosedCurve

/-- The divergence of a field on `ℂ` is the trace of its derivative. -/
private lemma complexDivergence_eq_divergence (g : ℂ → ℂ) (q : ℂ) :
    complexDivergence g q = divergence g q := by
  rw [divergence, LinearMap.trace_eq_matrix_trace ℝ Complex.basisOneI, Matrix.trace_fin_two]
  simp [LinearMap.toMatrix_apply, complexDivergence]

namespace IsSimpleClosedCurve

variable {φ v : ℝ → ℂ} {T : ℝ}

private lemma isClosed_range (h : IsSimpleClosedCurve φ v T) : IsClosed (range φ) :=
  h.image_Icc ▸ h.isC1Curve.isClosed_image

/-- The curve together with its inside is compact. -/
private lemma isCompact_range_union_enclosedBy (h : IsSimpleClosedCurve φ v T) :
    IsCompact (range φ ∪ enclosedBy (range φ)) := by
  -- the inside is the set of points with nonzero winding integral
  obtain ⟨σ, hσ, hw, -⟩ := h.exists_orientation
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  convert h.isC1Curve.isCompact_image_union h.apply_zero using 1
  rw [h.image_Icc]
  ext q
  by_cases hq : q ∈ range φ
  · simp [hq]
  · by_cases hqe : q ∈ enclosedBy (range φ) <;>
      simp [hq, hqe, hw q hq, hσ0, Real.pi_ne_zero]

private lemma isOpen_enclosedBy (h : IsSimpleClosedCurve φ v T) :
    IsOpen (enclosedBy (range φ)) := by
  refine isOpen_iff_mem_nhds.2 fun q hq => ?_
  filter_upwards [(h.isClosed_range.isOpen_compl.connectedComponentIn (x := q)).mem_nhds
    (mem_connectedComponentIn hq.1)] with z hz
  exact ⟨connectedComponentIn_subset _ _ hz, connectedComponentIn_eq hz ▸ hq.2⟩

/-- A simply connected open set that contains the curve contains its inside. -/
private lemma enclosedBy_subset (h : IsSimpleClosedCurve φ v T) {U : Set ℂ} (hU : IsOpen U)
    (hU_sc : IsSimplyConnected U) (hφ : range φ ⊆ U) : enclosedBy (range φ) ⊆ U := by
  /- Let `q` be enclosed but not in `U`. Then `z - q` has no zero in `U`, so it has a continuous
  logarithm there. The winding integral around `q` is the increment of the logarithm along the
  closed curve, which is zero. But the curve winds around `q`. -/
  intro q hq
  by_contra hqU
  obtain ⟨l, hl, hexp⟩ := Complex.exists_continuousOn_eqOn_exp_comp hU_sc hU
    (g := fun z => z - q) (by fun_prop) (by
      rintro ⟨z, hz, hz0⟩
      exact hqU (sub_eq_zero.1 hz0 ▸ hz))
  have hzero : windingIntegral φ v 0 T q = 0 := by
    have hincrement := (h.isC1Curve.sub_const q).integral_div_eq_sub (l := fun t => l (φ t))
      (hl.comp h.continuous.continuousOn fun t _ => hφ (mem_range_self t))
      fun t _ => hexp (hφ (mem_range_self t))
    rw [windingIntegral, hincrement, h.apply_zero, sub_self]
  obtain ⟨σ, hσ, hw, -⟩ := h.exists_orientation
  have hwq := hw q hq.1
  rw [hzero, indicator_of_mem hq] at hwq
  rcases hσ with rfl | rfl <;> simp [Real.pi_ne_zero] at hwq

/-- The curve has area zero. -/
private lemma volume_range (h : IsSimpleClosedCurve φ v T) : volume (range φ) = 0 := by
  -- it is the image of the plane under `z ↦ φ (re z)`, whose derivative has rank at most one
  have hd (z : ℂ) : HasFDerivWithinAt (fun z : ℂ => φ z.re)
      ((ContinuousLinearMap.toSpanSingleton ℝ (v z.re)).comp Complex.reCLM) univ z :=
    ((h.hasDerivAt z.re).hasFDerivAt.comp z Complex.reCLM.hasFDerivAt).hasFDerivWithinAt
  have himage := addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (fun z _ => hd z)
    fun z _ => by
      rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
      simp [LinearMap.toMatrix_apply]
  refine measure_mono_null ?_ himage
  rintro _ ⟨t, rfl⟩
  exact ⟨t, mem_univ _, by simp⟩

/-- If the curve follows a field whose divergence does not change sign inside, then the divergence
vanishes inside: the field has no flux through the curve. -/
private lemma complexDivergence_eq_zero (h : IsSimpleClosedCurve φ v T) {g : ℂ → ℂ}
    (hg : ContDiff ℝ 1 g) (hgv : ∀ t, g (φ t) = v t)
    (hsign : (∀ q ∈ enclosedBy (range φ), 0 ≤ complexDivergence g q) ∨
      ∀ q ∈ enclosedBy (range φ), complexDivergence g q ≤ 0) :
    ∀ q ∈ enclosedBy (range φ), complexDivergence g q = 0 := by
  /- By Green's theorem the flux of `g` through the curve is, up to sign, the integral of the
  divergence over the inside. The field is tangent to the curve, so the flux is zero. A continuous
  function of constant sign on an open set with zero integral vanishes there. -/
  obtain ⟨σ, hσ, hw, -⟩ := h.exists_orientation
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hD : Continuous (complexDivergence g) := by
    have := hg.continuous_fderiv one_ne_zero
    unfold complexDivergence
    fun_prop
  have hS := h.isOpen_enclosedBy
  set S := enclosedBy (range φ)
  have hzero : ∫ q in S, complexDivergence g q = 0 := by
    have hgreen := h.isC1Curve.integral_flux_eq h.apply_zero hg
    have hflux : ∫ t in 0..T, ((g (φ t)).re * (v t).im - (g (φ t)).im * (v t).re) = 0 := by
      simp [hgv, mul_comm]
    -- the winding integral is `2 π σ` on `S` and zero elsewhere, except on the curve, a null set
    have hinside : ∫ q, complexDivergence g q * (windingIntegral φ v 0 T q).im =
        2 * Real.pi * σ * ∫ q in S, complexDivergence g q := by
      rw [← integral_const_mul, ← integral_indicator hS.measurableSet]
      refine integral_congr_ae ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h.volume_range] with q hq
      rw [hw q hq]
      by_cases hqS : q ∈ S <;> simp [hqS, mul_comm]
    rw [hflux, hinside] at hgreen
    simpa [Real.pi_ne_zero, hσ0] using hgreen.symm
  have hvanish {D : ℂ → ℝ} (hDc : Continuous D) (hD0 : ∀ q ∈ S, 0 ≤ D q)
      (hDi : ∫ q in S, D q = 0) : EqOn D 0 S := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ hS hDc.continuousOn continuousOn_const
    exact (setIntegral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_iff' hS.measurableSet).2 (.of_forall hD0))
      ((hDc.continuousOn.integrableOn_compact h.isCompact_range_union_enclosedBy).mono_set
        subset_union_right)).1 hDi
  rcases hsign with hs | hs
  · exact hvanish hD hs hzero
  · intro q hq
    simpa using hvanish hD.neg (fun q hq => neg_nonneg.2 (hs q hq))
      (by simp [integral_neg, hzero]) hq

end IsSimpleClosedCurve
