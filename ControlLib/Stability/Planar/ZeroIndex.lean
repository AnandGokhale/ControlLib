/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import ControlLib.Stability.Planar.FieldIndexSum
import all ControlLib.Stability.Planar.FieldIndexSum
import all ControlLib.Stability.Planar.Green
import all ControlLib.Stability.Planar.WindingIntegral
public import Mathlib.LinearAlgebra.Complex.Module

/-!
# The index of a plane field along small circles
-/

@[expose] public section

-- these lemmas only serve the files that `import all` this one
set_option linter.privateModule false

open Filter Set Topology
open scoped ComplexConjugate

/-- `2 π i` times the index of `f` along the circle of radius `r` around `p`. -/
private noncomputable def circleIndexIntegral (f : ℂ → ℂ) (p : ℂ) (r : ℝ) : ℂ :=
  windingIntegral (fun θ => f (circleMap p r θ))
    (fun θ => fderiv ℝ f (circleMap p r θ) (circleMap 0 r θ * Complex.I)) 0 (2 * Real.pi) 0

/-- If `f (p + v)` stays closer to a linear field `κ v` than to `0`, then `f` turns along small
circles as `κ` does. -/
private lemma eventually_circleIndexIntegral_eq {f : ℂ → ℂ} {p : ℂ} (hf : ContDiffAt ℝ 1 f p)
    (hp : f p = 0) {κ : ℂ →L[ℝ] ℂ} {c δ : ℝ} (hδ : δ < c) (hκ : ∀ z, ‖κ z‖ = c * ‖z‖)
    (hfκ : ∀ z, ‖fderiv ℝ f p z - κ z‖ ≤ δ * ‖z‖) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, circleIndexIntegral f p r =
      ∫ θ in 0..(2 * Real.pi), κ (circleMap 0 r θ * Complex.I) / κ (circleMap 0 r θ) := by
  /- On the circle of radius `r`, `κ v` has norm `c r`. The derivative of `f` differs from `κ` by at
  most `δ r`, and `f (p + v)` differs from the derivative by at most `(c - δ) r / 2` when `r` is
  small. So `f` along the circle stays closer to `κ` than `κ` is to `0`, and two closed curves with
  this property turn equally often. -/
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (((hf.differentiableAt one_ne_zero).hasFDerivAt.isLittleO.def
      (show 0 < (c - δ) / 2 by linarith)).and (hf.eventually (by simp)))
  filter_upwards [Ioo_mem_nhdsGT hρ] with r hr
  have hmem θ : circleMap p r θ ∈ Metric.ball p ρ :=
    Metric.closedBall_subset_ball hr.2 (circleMap_mem_closedBall p hr.1.le θ)
  have hsub θ : circleMap p r θ - p = circleMap 0 r θ := by simp [circleMap]
  have hnorm θ : ‖circleMap 0 r θ‖ = r := by simp [abs_of_pos hr.1]
  have hclose θ : ‖f (circleMap p r θ) - κ (circleMap 0 r θ)‖ < ‖κ (circleMap 0 r θ)‖ := by
    have hflin : ‖f (circleMap p r θ) - fderiv ℝ f p (circleMap 0 r θ)‖ ≤ (c - δ) / 2 * r := by
      simpa only [hp, sub_zero, hsub, hnorm] using (hball _ (hmem θ)).1
    have hlinκ : ‖fderiv ℝ f p (circleMap 0 r θ) - κ (circleMap 0 r θ)‖ ≤ δ * r := by
      simpa only [hnorm] using hfκ (circleMap 0 r θ)
    calc ‖f (circleMap p r θ) - κ (circleMap 0 r θ)‖
        ≤ ‖f (circleMap p r θ) - fderiv ℝ f p (circleMap 0 r θ)‖ +
          ‖fderiv ℝ f p (circleMap 0 r θ) - κ (circleMap 0 r θ)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (c - δ) / 2 * r + δ * r := add_le_add hflin hlinκ
      _ < c * r := by nlinarith [hr.1]
      _ = ‖κ (circleMap 0 r θ)‖ := by rw [hκ, hnorm]
  have hfc := (isC1Curve_circleMap p r).comp_contDiffAt (f := f) fun θ _ => (hball _ (hmem θ)).2
  have hκc := (isC1Curve_circleMap 0 r).comp_contDiffAt (f := κ) fun θ _ => κ.contDiff.contDiffAt
  simpa [circleIndexIntegral, windingIntegral] using
    hfc.integral_div_eq_of_norm_sub_lt hκc (by rw [circleMap_zero_eq])
      (by rw [circleMap_zero_eq]) fun θ _ => hclose θ

/-- A real linear map of the plane is `z ↦ α z + β z̄`. -/
private lemma apply_eq_mul_add_mul_conj (M : ℂ →L[ℝ] ℂ) (z : ℂ) :
    M z = (M 1 - Complex.I * M Complex.I) / 2 * z +
      (M 1 + Complex.I * M Complex.I) / 2 * conj z := by
  have hz' : conj z = z.re - z.im * Complex.I := by
    apply Complex.ext <;> simp
  rw [apply_eq_re_mul_add_im_mul]
  linear_combination -((M 1 - Complex.I * M Complex.I) / 2) * (Complex.re_add_im z).symm -
    (M 1 + Complex.I * M Complex.I) / 2 * hz' + (z.im * M Complex.I : ℂ) * Complex.I_sq

/-- The determinant of `z ↦ α z + β z̄` is `|α|² - |β|²`. -/
private lemma det_eq_sq_sub_sq (M : ℂ →L[ℝ] ℂ) :
    M.det = ‖(M 1 - Complex.I * M Complex.I) / 2‖ ^ 2 -
      ‖(M 1 + Complex.I * M Complex.I) / 2‖ ^ 2 := by
  have h : M.det = (M 1).re * (M Complex.I).im - (M Complex.I).re * (M 1).im := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply]
  rw [h, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply]
  ring

private lemma integral_const_two_pi_mul (z : ℂ) :
    ∫ _ in 0..(2 * Real.pi), z = 2 * Real.pi * z := by
  simp

/-- At a zero where the derivative preserves orientation, the field turns once, the way the circle
does. -/
private lemma eventually_circleIndexIntegral_of_det_pos {f : ℂ → ℂ} {p : ℂ}
    (hf : ContDiffAt ℝ 1 f p) (hp : f p = 0) (hdet : 0 < (fderiv ℝ f p).det) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, circleIndexIntegral f p r = 2 * Real.pi * Complex.I := by
  -- the derivative is `z ↦ α z + β z̄` with `|β| < |α|`, so `f` turns as `z ↦ α z` does
  set M := fderiv ℝ f p with hM
  rw [det_eq_sq_sub_sq] at hdet
  set α := (M 1 - Complex.I * M Complex.I) / 2 with hα
  set β := (M 1 + Complex.I * M Complex.I) / 2 with hβ
  have hlt : ‖β‖ < ‖α‖ := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)
  have hα0 : α ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt hlt)
  filter_upwards [eventually_circleIndexIntegral_eq hf hp (κ := ContinuousLinearMap.mul ℝ ℂ α)
    hlt (by simp) (fun z => by rw [← hM, apply_eq_mul_add_mul_conj M z]; simp [hα, hβ]),
    self_mem_nhdsWithin] with r hr hr0
  rw [hr, ← integral_const_two_pi_mul]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have hne : circleMap 0 r θ ≠ 0 := circleMap_ne_center (ne_of_gt hr0)
  simp only [ContinuousLinearMap.mul_apply']
  field_simp

/-- At a zero where the derivative reverses orientation, the field turns once, against the
circle. -/
private lemma eventually_circleIndexIntegral_of_det_neg {f : ℂ → ℂ} {p : ℂ}
    (hf : ContDiffAt ℝ 1 f p) (hp : f p = 0) (hdet : (fderiv ℝ f p).det < 0) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, circleIndexIntegral f p r = -(2 * Real.pi * Complex.I) := by
  -- the derivative is `z ↦ α z + β z̄` with `|α| < |β|`, so `f` turns as `z ↦ β z̄` does
  set M := fderiv ℝ f p with hM
  rw [det_eq_sq_sub_sq] at hdet
  set α := (M 1 - Complex.I * M Complex.I) / 2 with hα
  set β := (M 1 + Complex.I * M Complex.I) / 2 with hβ
  have hlt : ‖α‖ < ‖β‖ := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)
  have hβ0 : β ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt hlt)
  filter_upwards [eventually_circleIndexIntegral_eq hf hp
    (κ := (ContinuousLinearMap.mul ℝ ℂ β).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ))
    hlt (by simp) (fun z => by rw [← hM, apply_eq_mul_add_mul_conj M z]; simp [hα, hβ]),
    self_mem_nhdsWithin] with r hr hr0
  rw [hr, ← mul_neg, ← integral_const_two_pi_mul]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have hne : conj (circleMap 0 r θ) ≠ 0 :=
    (map_ne_zero _).2 (circleMap_ne_center (ne_of_gt hr0))
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_mul, Complex.conj_I]
  field_simp

/-- Near a point where it does not vanish, the field does not turn. -/
private lemma eventually_circleIndexIntegral_of_ne_zero {f : ℂ → ℂ} {p : ℂ}
    (hf : ContDiffAt ℝ 1 f p) (hp : f p ≠ 0) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, circleIndexIntegral f p r = 0 := by
  -- along a small circle `f` stays in a disc around `f p` that does not contain `0`
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hf.continuousAt.eventually (Metric.closedBall_mem_nhds (f p)
      (half_pos (norm_pos_iff.2 hp)))).and (hf.eventually (by simp)))
  filter_upwards [Ioo_mem_nhdsGT hρ] with r hr
  have hmem θ : circleMap p r θ ∈ Metric.ball p ρ :=
    Metric.closedBall_subset_ball hr.2 (circleMap_mem_closedBall p hr.1.le θ)
  exact ((isC1Curve_circleMap p r).comp_contDiffAt (f := f) fun θ _ =>
    (hball _ (hmem θ)).2).windingIntegral_eq_zero (by rw [circleMap_zero_eq])
    (c := f p) (R := ‖f p‖ / 2)
    (fun θ _ => by simpa [dist_eq_norm] using (hball _ (hmem θ)).1) (by simpa using hp)

/-- Around an isolated zero the index along a circle does not depend on the radius. -/
private lemma im_circleIndexIntegral_eq {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f) {p : ℂ} {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (hne : ∀ q ∈ Metric.closedBall p R, q ≠ p → f q ≠ 0) :
    (circleIndexIntegral f p R).im = (circleIndexIntegral f p r).im := by
  /- The large circle winds once around `p`, and around no other zero of `f`. So the turning of `f`
  along it is the turning along the small circle around `p`. -/
  have hR := hr.trans hrR
  have hcentre := windingIntegral_circleMap (Metric.mem_ball_self (x := p) hR)
  have hdisjoint : Disjoint (Metric.closedBall p r) (circleMap p R '' Icc 0 (2 * Real.pi)) := by
    rw [disjoint_left]
    rintro _ hmem ⟨θ, -, rfl⟩
    rw [Metric.mem_closedBall, show dist (circleMap p R θ) p = R by
      simp [dist_eq_norm, abs_of_pos hR]] at hmem
    exact hrR.not_ge hmem
  have hsum := (isC1Curve_circleMap p R).im_windingIntegral_comp_eq_sum (circleMap_zero_eq p R) hf
    (fun θ _ => hne _ (circleMap_mem_closedBall p hR.le θ) (circleMap_ne_center hR.ne'))
    (Z := {p}) hr (by simpa using hdisjoint) (by simp)
    (by simp [hcentre, Real.pi_ne_zero]) (fun q _ hfq hw => by
      -- a zero `q ≠ p` is outside the large circle, which does not wind around it
      by_contra hqp
      refine hw ?_
      rw [windingIntegral_circleMap_eq_zero hR.le fun hmem =>
        hne q hmem (by simpa using hqp) hfq, Complex.zero_im])
  rw [Finset.sum_singleton, hcentre,
    show (2 * Real.pi * Complex.I : ℂ).im = 2 * Real.pi by simp,
    inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul] at hsum
  exact hsum
