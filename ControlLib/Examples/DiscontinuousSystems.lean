/-
Copyright (c) 2026 Francesco Bullo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Francesco Bullo
-/
module

public import ControlLib.Systems.DifferentialInclusion
public import ControlLib.ODEs.InclusionUniqueness
public import ControlLib.Stability.Inclusion.LyapunovTheorems
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Examples: solutions of discontinuous differential equations

Scalar differential equations `ẋ = X(x)` whose vector field is discontinuous or not Lipschitz,
read as differential inclusions `ẋ ∈ {X(x)}` (`DifferentialInclusion.ofVectorField`).  A
*classical* solution has a derivative equal to `X(x(t))` at every time; a Carathéodory solution
(`DifferentialInclusion.IsSolutionOn`) only at almost every time.

* A field that jumps from `1` to `-1` across `0` has no solution of either kind starting at `0`.
* The field `-sign(x)` is discontinuous at `0`, yet has a classical solution from every state.
* The continuous field `√|x|` has two different classical solutions starting at `0`.
* A field equal to `1` for `x > 0`, to `1/2` at `0` and to `-1` for `x < 0` has two Carathéodory
  solutions starting at `0`, `t ↦ t` and `t ↦ -t`, and no classical one: by Darboux's theorem a
  derivative cannot jump from `1/2` to `1`.
* The field equal to `1` at rational points and to `-1` elsewhere is discontinuous everywhere, yet
  its Filippov map is `{-1}` (`filippovMap`) and its Filippov solutions from `x₀` are exactly
  `t ↦ x₀ - t`.
* A one-sided Lipschitz bound for almost every pair of points does not give uniqueness.  The
  field equal to `0` at `0` and to `1` elsewhere has two Carathéodory solutions from `0` but one
  Filippov solution, and `sign(x)` has three Filippov solutions from `0`.
* A brick on a frictional ramp, `v̇ = a - b sign(v)`: its Filippov map, uniqueness of its Filippov
  solutions, and, when `|a| < b`, the bound `|v(t)| ≤ max (|v(0)| - (b - |a|) t) 0`, so the brick
  stops in finite time.
* The generalized gradient of `|y|` at `0` is `[-1, 1]` (`clarkeGradient`), and `-|y|` is not
  regular at `0` (`IsClarkeRegularAt`).
* `y ↦ y ^ 2 sin (1 / y)` is differentiable with derivative `0` at `0`, yet its generalized
  gradient there is `[-1, 1]`.
* The distance to the boundary of the square `[-1, 1] ^ 2` has the center as its only critical
  point.
* The nonsmooth harmonic oscillator with friction `k ≥ 0` has a strongly stable origin.  For
  `k ≥ 1` the origin is not strongly asymptotically stable: every `(c, 0)` is an equilibrium.
* Proximal subdifferentials (`proximalSubdifferential`): that of `|y|` is `[-1, 1]` at `0`, that of
  `-|y|` is empty at `0`, and that of `√|y|` is all of `ℝ` at `0`, so `0` is a critical point of
  `√|y|` even though the function is not Lipschitz there.
-/

@[expose] public section

open Set Filter Topology Metric MeasureTheory DifferentialInclusion

/-! ## A field with no solution from the discontinuity -/

-- The field equal to `-1` for `x > 0` and to `1` for `x ≤ 0` has no solution on `[0, T]`,
-- `T > 0`, starting at `0`, not even in the sense of Carathéodory: while `x ≤ 0` the velocity is
-- `1`, so `x` cannot stay at `0`, and while `x > 0` the velocity is `-1`, so `x` cannot become
-- positive.  In particular it has no classical solution from `0`.
-- Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
-- Example 5.
example {T : ℝ} (hT : 0 < T) {x : ℝ → ℝ} (hx0 : x 0 = 0) :
    ¬ (ofVectorField fun y : ℝ => if 0 < y then (-1 : ℝ) else 1).IsSolutionOn x (Icc 0 T) := by
  intro h
  have hcont := h.continuousOn ordConnected_Icc
  obtain ⟨v, hvF, hv⟩ := h
  -- on a segment where the field is a constant `c` along `x`, `x` moves with speed `c`
  have hseg : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → ∀ c : ℝ,
      (∀ τ ∈ Ioc s t, (if 0 < x τ then (-1 : ℝ) else 1) = c) → x t = x s + (t - s) * c := by
    intro s t hs hst htT c hc
    have hJ : Icc s t ⊆ Icc 0 T := Icc_subset_Icc hs htT
    have hae : ∀ᵐ τ, τ ∈ uIoc s t → v τ = c := by
      filter_upwards [hvF] with τ hτ hτst
      rw [uIoc_of_le hst] at hτst
      rw [← hc τ hτst]
      exact hτ (hJ (Ioc_subset_Icc_self hτst))
    have h_eq := (hv s t hst hJ).2
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const,
      smul_eq_mul] at h_eq
    linarith
  -- `x ≤ 0` on `[0, T]`: after the last time `x` is nonpositive, it moves with speed `-1`
  have hle : ∀ t ∈ Icc 0 T, x t ≤ 0 := by
    intro t₁ ht₁
    by_contra hpos
    replace hpos := not_le.1 hpos
    have hclosed : IsClosed (Icc 0 t₁ ∩ x ⁻¹' Iic 0) :=
      (hcont.mono (Icc_subset_Icc_right ht₁.2)).preimage_isClosed_of_isClosed isClosed_Icc
        isClosed_Iic
    obtain ⟨s, ⟨hs, hxs⟩, hsmax⟩ := (isCompact_Icc.of_isClosed_subset hclosed
      inter_subset_left).exists_isGreatest ⟨0, ⟨⟨le_rfl, ht₁.1⟩, by simp [hx0]⟩⟩
    have := hseg s t₁ hs.1 hs.2 ht₁.2 (-1) fun τ hτ => by
      have hτpos : 0 < x τ := by
        by_contra hτ'
        exact absurd (hsmax ⟨⟨hs.1.trans hτ.1.le, hτ.2⟩, not_lt.1 hτ'⟩) (not_le.2 hτ.1)
      simp [hτpos]
    simp only [mem_preimage, mem_Iic] at hxs
    linarith [hs.2]
  -- then the velocity is `1` on `(0, T]`, and `x T = T > 0`
  have := hseg 0 T le_rfl hT.le le_rfl 1 fun τ hτ => by
    simp [not_lt.2 (hle τ (Ioc_subset_Icc_self hτ))]
  linarith [hle T ⟨hT.le, le_rfl⟩]

/-! ## A discontinuous field with classical solutions -/

-- The field `-sign(x)` is discontinuous at `0`, yet it has a classical solution from every
-- state: `t ↦ x₀ - t` on `[0, x₀)` from `x₀ > 0`, `t ↦ x₀ + t` on `[0, -x₀)` from `x₀ < 0`, and
-- the constant `0` from `0`.
-- Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
-- Example 6.
example {x₀ : ℝ} :
    ∀ t ∈ Ico 0 x₀, HasDerivAt (fun t => x₀ - t) (-Real.sign (x₀ - t)) t := by
  intro t ht
  rw [Real.sign_of_pos (sub_pos.2 ht.2)]
  simpa using (hasDerivAt_id t).const_sub x₀

example {x₀ : ℝ} :
    ∀ t ∈ Ico 0 (-x₀), HasDerivAt (fun t => x₀ + t) (-Real.sign (x₀ + t)) t := by
  intro t ht
  rw [Real.sign_of_neg (by linarith [ht.2])]
  simpa using (hasDerivAt_id t).const_add x₀

example : ∀ t : ℝ, HasDerivAt (fun _ : ℝ => (0 : ℝ)) (-Real.sign 0) t := by
  intro t
  simpa using hasDerivAt_const t (0 : ℝ)

/-! ## A continuous field with two solutions from the same state -/

-- The field `√|x|` is continuous but not Lipschitz at `0`, and solutions from `0` are not unique:
-- besides the constant `0`, `t ↦ t² / 4` is a classical solution on `[0, ∞)`, and both are
-- solutions of the inclusion `ẋ ∈ {√|x|}` on `[0, ∞)`.
-- Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
-- Example 7.
example : ∀ t ∈ Ici (0 : ℝ), HasDerivAt (fun t : ℝ => t ^ 2 / 4) (√|t ^ 2 / 4|) t := by
  intro t ht
  have h : √|t ^ 2 / 4| = t / 2 := by
    rw [abs_of_nonneg (by positivity), show t ^ 2 / 4 = (t / 2) ^ 2 by ring,
      Real.sqrt_sq (by linarith [mem_Ici.1 ht])]
  rw [h]
  convert (hasDerivAt_pow 2 t).div_const 4 using 1
  ring

example : (ofVectorField fun y : ℝ => √|y|).IsSolutionOn (fun _ => 0) (Ici 0) ∧
    (ofVectorField fun y : ℝ => √|y|).IsSolutionOn (fun t => t ^ 2 / 4) (Ici 0) := by
  refine ⟨isSolutionOn_const (by simp [IsEquilibrium]) _, fun t => t / 2, ?_, fun a b hab _ => ?_⟩
  · refine ae_of_all _ fun t ht => ?_
    simp only [ofVectorField_F, mem_singleton_iff]
    rw [abs_of_nonneg (by positivity), show t ^ 2 / 4 = (t / 2) ^ 2 by ring,
      Real.sqrt_sq (by linarith [mem_Ici.1 ht])]
  · refine ⟨(continuous_id.div_const 2).intervalIntegrable _ _, ?_⟩
    rw [intervalIntegral.integral_div, integral_id]
    ring

/-! ## Carathéodory solutions without a classical solution -/

-- The field equal to `1` for `x > 0`, to `1/2` at `0` and to `-1` for `x < 0` has two
-- Carathéodory solutions starting at `0`, `t ↦ t` and `t ↦ -t`: each satisfies the equation at
-- every time except `t = 0`.  It has no classical solution on `[0, T]` from `0`, even one whose
-- derivative is not continuous: such a solution would become positive, so its derivative would
-- jump from `1/2` to `1`, which Darboux's theorem forbids.
-- Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
-- Example 9.
example :
    (ofVectorField fun y : ℝ => if 0 < y then (1 : ℝ) else if y = 0 then 1 / 2 else -1).IsSolutionOn
      (fun t => t) (Ici 0) ∧
    (ofVectorField fun y : ℝ => if 0 < y then (1 : ℝ) else if y = 0 then 1 / 2 else -1).IsSolutionOn
      (fun t => -t) (Ici 0) := by
  refine ⟨⟨fun _ => 1, ?_, fun a b _ _ => ⟨intervalIntegrable_const, by simp⟩⟩,
    ⟨fun _ => -1, ?_, fun a b _ _ => ⟨intervalIntegrable_const, by simp; ring⟩⟩⟩
  · filter_upwards [Measure.ae_ne volume 0] with t ht0 ht
    have : 0 < t := lt_of_le_of_ne (mem_Ici.1 ht) (Ne.symm ht0)
    simp [this]
  · filter_upwards [Measure.ae_ne volume 0] with t ht0 ht
    have : 0 < t := lt_of_le_of_ne (mem_Ici.1 ht) (Ne.symm ht0)
    simp [this.ne', not_lt.2 (neg_nonpos.2 this.le)]

example {T : ℝ} (hT : 0 < T) {x : ℝ → ℝ} (hx0 : x 0 = 0) :
    ¬ ∀ t ∈ Icc 0 T, HasDerivWithinAt x
      ((fun y : ℝ => if 0 < y then (1 : ℝ) else if y = 0 then 1 / 2 else -1) (x t))
      (Icc 0 T) t := by
  intro hd
  set X : ℝ → ℝ := fun y => if 0 < y then (1 : ℝ) else if y = 0 then 1 / 2 else -1 with hX
  -- `x` is positive at some `t ∈ (0, T]`, since its derivative at `0` is `1/2`
  have h0 : X (x 0) = 1 / 2 := by simp [hX, hx0]
  have hslope := hasDerivWithinAt_iff_tendsto_slope.1 (hd 0 ⟨le_rfl, hT.le⟩)
  rw [h0] at hslope
  have hne : (𝓝[Icc 0 T \ {0}] (0 : ℝ)).NeBot := by
    rw [Icc_sdiff_left]
    exact left_nhdsWithin_Ioc_neBot hT
  have hev : ∀ᶠ s in 𝓝[Icc 0 T \ {0}] (0 : ℝ), 0 < slope x 0 s ∧ s ∈ Icc 0 T \ {0} :=
    (hslope.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and self_mem_nhdsWithin
  obtain ⟨t, hst, ⟨ht0, htT⟩, htne⟩ := hev.exists
  have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm htne)
  have hxt : 0 < x t := by
    rw [slope_def_field, hx0, sub_zero, sub_zero] at hst
    exact (div_pos_iff_of_pos_right htpos).1 hst
  -- Darboux: the derivative takes the value `3/4` between `0` and `t`, which `X` never does
  obtain ⟨c, -, hc⟩ := exists_hasDerivWithinAt_eq_of_gt_of_lt ht0
    (fun s hs => (hd s ⟨hs.1, hs.2.trans htT⟩).mono (Icc_subset_Icc_right htT))
    (m := 3 / 4) (by rw [h0]; norm_num) (by simp [hX, hxt]; norm_num)
  simp only [hX] at hc
  split_ifs at hc <;> norm_num at hc

/-! ## A field discontinuous everywhere with unique Filippov solutions -/

-- The field equal to `1` at rational points and to `-1` elsewhere is discontinuous everywhere.
-- The rationals form a null set, so its Filippov map is `{-1}` at every point, and its Filippov
-- solutions from `x₀` are exactly `t ↦ x₀ - t`.
-- Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
-- Example 12.
open Classical in
example (x : ℝ) :
    filippovMap (fun y : ℝ => if y ∈ range ((↑) : ℚ → ℝ) then (1 : ℝ) else -1) x = {-1} := by
  rw [filippovMap_congr_ae (Y := fun _ => (-1 : ℝ)), filippovMap_const]
  filter_upwards [compl_mem_ae_iff.2 ((countable_range ((↑) : ℚ → ℝ)).measure_zero volume)]
    with y hy
  simp [show y ∉ range ((↑) : ℚ → ℝ) from hy]

open Classical in
example (x₀ : ℝ) {x : ℝ → ℝ} (hx0 : x 0 = x₀) :
    (filippov fun y : ℝ => if y ∈ range ((↑) : ℚ → ℝ) then (1 : ℝ) else -1).IsSolutionOn x
      (Ici 0) ↔ ∀ t, 0 ≤ t → x t = x₀ - t := by
  have hF : (filippov fun y : ℝ => if y ∈ range ((↑) : ℚ → ℝ) then (1 : ℝ) else -1) =
      ofVectorField fun _ => -1 := by
    refine DifferentialInclusion.ext (funext fun y => ?_)
    simp only [filippov_F, ofVectorField_F]
    rw [filippovMap_congr_ae (Y := fun _ => (-1 : ℝ)), filippovMap_const]
    filter_upwards [compl_mem_ae_iff.2 ((countable_range ((↑) : ℚ → ℝ)).measure_zero volume)]
      with y hy
    simp [show y ∉ range ((↑) : ℚ → ℝ) from hy]
  rw [hF]
  constructor
  · rintro ⟨v, hv, hint⟩ t ht
    have h := (hint 0 t ht Icc_subset_Ici_self).2
    have hconst : ∫ s in (0 : ℝ)..t, v s = ∫ _ in (0 : ℝ)..t, (-1 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hv] with s hs hsI
      rw [uIoc_of_le ht] at hsI
      exact hs (mem_Ici.2 hsI.1.le)
    rw [hconst, intervalIntegral.integral_const, smul_eq_mul, hx0] at h
    linarith
  · intro h
    refine ⟨fun _ => -1, Eventually.of_forall fun _ _ => rfl,
      fun a b hab hI => ⟨intervalIntegrable_const, ?_⟩⟩
    rw [h b (hI ⟨hab, le_rfl⟩), h a (hI ⟨le_rfl, hab⟩), intervalIntegral.integral_const,
      smul_eq_mul]
    ring

/-! ## Uniqueness of Carathéodory and Filippov solutions -/

-- A one-sided Lipschitz bound for almost every pair of points does not give uniqueness.  The
-- set-valued map equal to `[0, 1]` at `0` and to `{1}` elsewhere satisfies the bound with `L = 0`
-- for almost every pair, and has the two solutions `t ↦ t` and `t ↦ 0` from `0`.  Uniqueness needs
-- the bound for every pair (`IsSolutionOn.eqOn_of_setValuedOneSidedLipschitzOn`).
-- Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
-- Proposition S3.
example : ∀ᵐ p : ℝ × ℝ, ∀ v ∈ (if p.1 = 0 then Icc (0 : ℝ) 1 else {1}),
    ∀ v' ∈ (if p.2 = 0 then Icc (0 : ℝ) 1 else {1}),
      (v - v') * (p.1 - p.2) ≤ 0 * (p.1 - p.2) ^ 2 := by
  have h1 : ∀ᵐ p : ℝ × ℝ, p.1 ≠ 0 := by
    rw [ae_iff]
    have : {p : ℝ × ℝ | ¬ p.1 ≠ 0} = {0} ×ˢ univ := by ext; simp
    rw [this, Measure.volume_eq_prod, Measure.prod_prod]; simp
  have h2 : ∀ᵐ p : ℝ × ℝ, p.2 ≠ 0 := by
    rw [ae_iff]
    have : {p : ℝ × ℝ | ¬ p.2 ≠ 0} = univ ×ˢ {0} := by ext; simp
    rw [this, Measure.volume_eq_prod, Measure.prod_prod]; simp
  filter_upwards [h1, h2] with p hp1 hp2 v hv v' hv'
  simp only [hp1, hp2, ite_false, mem_singleton_iff] at hv hv'
  simp [hv, hv']

example : (⟨fun y => if y = 0 then Icc (0 : ℝ) 1 else {1}⟩ : DifferentialInclusion ℝ).IsSolutionOn
      (fun t => t) (Icc 0 1) ∧
    (⟨fun y => if y = 0 then Icc (0 : ℝ) 1 else {1}⟩ : DifferentialInclusion ℝ).IsSolutionOn
      (fun _ => 0) (Icc 0 1) := by
  refine ⟨⟨fun _ => 1, Eventually.of_forall fun t _ => ?_, fun a b _ _ =>
    ⟨intervalIntegrable_const, by simp⟩⟩, ⟨fun _ => 0, Eventually.of_forall fun _ _ => by simp,
      fun a b _ _ => ⟨intervalIntegrable_const, by simp⟩⟩⟩
  dsimp only
  split_ifs <;> simp

-- The field equal to `0` at `0` and to `1` elsewhere has the two Carathéodory solutions
-- `t ↦ 0` and `t ↦ t` from `0`.  Its Filippov map is `{1}` at every point, so `t ↦ t` is its
-- only Filippov solution from `0`.
-- Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
-- Example 10.
example : (ofVectorField fun y : ℝ => if y = 0 then 0 else 1).IsSolutionOn (fun _ => 0) (Ici 0) ∧
    (ofVectorField fun y : ℝ => if y = 0 then 0 else 1).IsSolutionOn (fun t => t) (Ici 0) := by
  refine ⟨⟨fun _ => 0, Eventually.of_forall fun _ _ => by simp, fun a b _ _ =>
    ⟨intervalIntegrable_const, by simp⟩⟩, ⟨fun _ => 1, ?_, fun a b _ _ =>
    ⟨intervalIntegrable_const, by simp⟩⟩⟩
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with t ht _
  simp [show t ≠ 0 from ht]

example (x : ℝ) : filippovMap (fun y : ℝ => if y = 0 then (0 : ℝ) else 1) x = {1} := by
  rw [filippovMap_congr_ae (Y := fun _ => (1 : ℝ)), filippovMap_const]
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with y hy
  simp [show y ≠ 0 from hy]

example {x : ℝ → ℝ} (hx0 : x 0 = 0) :
    (filippov fun y : ℝ => if y = 0 then (0 : ℝ) else 1).IsSolutionOn x (Ici 0) ↔
      ∀ t, 0 ≤ t → x t = t := by
  have hF : (filippov fun y : ℝ => if y = 0 then (0 : ℝ) else 1) = ofVectorField fun _ => 1 := by
    refine DifferentialInclusion.ext (funext fun y => ?_)
    simp only [filippov_F, ofVectorField_F]
    rw [filippovMap_congr_ae (Y := fun _ => (1 : ℝ)), filippovMap_const]
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with y hy
    simp [show y ≠ 0 from hy]
  rw [hF]
  constructor
  · rintro ⟨v, hv, hint⟩ t ht
    have h := (hint 0 t ht Icc_subset_Ici_self).2
    have hconst : ∫ s in (0 : ℝ)..t, v s = ∫ _ in (0 : ℝ)..t, (1 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hv] with s hs hsI
      rw [uIoc_of_le ht] at hsI
      exact hs (mem_Ici.2 hsI.1.le)
    rw [hconst, intervalIntegral.integral_const, smul_eq_mul, hx0] at h
    linarith
  · intro h
    refine ⟨fun _ => 1, Eventually.of_forall fun _ _ => rfl,
      fun a b hab hI => ⟨intervalIntegrable_const, ?_⟩⟩
    rw [h b (hI ⟨hab, le_rfl⟩), h a (hI ⟨le_rfl, hab⟩), intervalIntegral.integral_const,
      smul_eq_mul, mul_one]

-- The field `sign(x)` has three Filippov solutions from `0`: `t ↦ -t`, `t ↦ 0` and `t ↦ t`.
-- Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
-- Example 11.
example : (filippov Real.sign).IsSolutionOn (fun t => -t) (Ici 0) ∧
    (filippov Real.sign).IsSolutionOn (fun _ => 0) (Ici 0) ∧
    (filippov Real.sign).IsSolutionOn (fun t => t) (Ici 0) := by
  -- `F[sign] = -F[-sign]`, and `F[-sign]` is known
  have hneg : ∀ x v, v ∈ filippovMap (fun y : ℝ => -Real.sign y) x →
      -v ∈ filippovMap (fun y : ℝ => Real.sign y) x := fun x v hv => by
    have h := image_filippovMap_subset (-ContinuousLinearMap.id ℝ ℝ)
      (fun y : ℝ => -Real.sign y) x
    simp only [neg_apply, ContinuousLinearMap.coe_id', id_eq, neg_neg] at h
    exact h ⟨v, hv, rfl⟩
  refine ⟨⟨fun _ => -1, ?_, fun a b _ _ => ⟨intervalIntegrable_const, by simp; ring⟩⟩,
    ⟨fun _ => 0, Eventually.of_forall fun _ _ => ?_, fun a b _ _ =>
      ⟨intervalIntegrable_const, by simp⟩⟩,
    ⟨fun _ => 1, ?_, fun a b _ _ => ⟨intervalIntegrable_const, by simp⟩⟩⟩
  · filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with t ht htI
    have hpos : 0 < t := lt_of_le_of_ne htI (Ne.symm ht)
    have := hneg (-t) 1 (by
      rw [filippovMap_neg_sign_of_ne_zero (by linarith)]
      simp [Real.sign_of_neg (by linarith : -t < 0)])
    simpa using this
  · simpa using hneg 0 0 (by rw [filippovMap_neg_sign_zero]; simp)
  · filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with t ht htI
    have hpos : 0 < t := lt_of_le_of_ne htI (Ne.symm ht)
    have := hneg t (-1) (by
      rw [filippovMap_neg_sign_of_ne_zero hpos.ne']; simp [Real.sign_of_pos hpos])
    simpa using this

/-! ## A brick on a frictional ramp -/

-- The velocity of a brick on a ramp of inclination `θ` with Coulomb friction coefficient `ν`
-- obeys `v̇ = a - b sign(v)` with `a = g sin θ` and `b = ν g cos θ`.  The Filippov map is the
-- segment `[a - b, a + b]` at `v = 0` and `{a - b sign(v)}` elsewhere.  Since `sign` is
-- nondecreasing, the field is one-sided Lipschitz with constant `0`, so Filippov solutions are
-- unique.  When `ν > tan θ`, that is `|a| < b`, the speed decreases at rate at least `b - |a|`
-- and the brick stops in finite time and stays stopped.
-- Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
-- Example 2.
example {a b : ℝ} (hb : 0 ≤ b) :
    filippovMap (fun v : ℝ => a - b * Real.sign v) 0 = Icc (a - b) (a + b) := by
  have hs : ∀ y : ℝ, |Real.sign y| ≤ 1 := fun y => by
    rcases Real.sign_apply_eq y with h | h | h <;> simp [h]
  have h1 : (fun v : ℝ => a - b * Real.sign v) =
      fun v => a + (b • ContinuousLinearMap.id ℝ ℝ) (-Real.sign v) := by
    funext v; simp; ring
  rw [h1, filippovMap_const_add, filippovMap_clm_comp (M := 1) _
    (Eventually.of_forall fun y => by rw [norm_neg, Real.norm_eq_abs]; exact hs y),
    filippovMap_neg_sign_zero]
  ext v
  simp only [mem_vadd_set, mem_image, mem_Icc, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.coe_id', id_eq, smul_eq_mul, vadd_eq_add]
  constructor
  · rintro ⟨_, ⟨d, ⟨hd1, hd2⟩, rfl⟩, rfl⟩
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    rcases eq_or_lt_of_le hb with rfl | hbpos
    · exact ⟨0, ⟨0, ⟨by norm_num, by norm_num⟩, by simp⟩, by linarith⟩
    · refine ⟨v - a, ⟨(v - a) / b, ⟨?_, ?_⟩, by field_simp⟩, by ring⟩
      · rw [le_div_iff₀ hbpos]; linarith
      · rw [div_le_iff₀ hbpos]; linarith

example {a b v : ℝ} (hv : v ≠ 0) :
    filippovMap (fun v : ℝ => a - b * Real.sign v) v = {a - b * Real.sign v} := by
  refine filippovMap_eq_singleton_of_continuousAt ?_
  refine (continuousAt_const (y := a - b * Real.sign v)).congr ?_
  rcases hv.lt_or_gt with h | h
  · filter_upwards [Iio_mem_nhds h] with y hy
    rw [Real.sign_of_neg h, Real.sign_of_neg hy]
  · filter_upwards [Ioi_mem_nhds h] with y hy
    rw [Real.sign_of_pos h, Real.sign_of_pos hy]

example {a b t₀ t₁ : ℝ} (hb : 0 ≤ b) {x y : ℝ → ℝ}
    (hx : (filippov fun v : ℝ => a - b * Real.sign v).IsSolutionOn x (Icc t₀ t₁))
    (hy : (filippov fun v : ℝ => a - b * Real.sign v).IsSolutionOn y (Icc t₀ t₁))
    (h₀ : x t₀ = y t₀) : EqOn x y (Icc t₀ t₁) := by
  have hs : ∀ y : ℝ, |Real.sign y| ≤ 1 := fun y => by
    rcases Real.sign_apply_eq y with h | h | h <;> simp [h]
  refine hx.eqOn_filippov_of_essOneSidedLipschitzOn (fun z => ⟨|a| + b, Eventually.of_forall
    fun w => ?_⟩) (fun z => ⟨univ, univ_mem, 0, ae_of_all _ fun q _ _ => ?_⟩) hy h₀
  · rw [Real.norm_eq_abs]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hb]
    nlinarith [hs w, abs_nonneg (Real.sign w)]
  · rw [Real.inner_apply, zero_mul]
    have hmono : 0 ≤ (Real.sign q.1 - Real.sign q.2) * (q.1 - q.2) := by
      rcases lt_trichotomy q.1 0 with h1 | h1 | h1 <;>
      rcases lt_trichotomy q.2 0 with h2 | h2 | h2 <;>
      simp [Real.sign_of_neg, Real.sign_of_pos, h1, h2] <;> nlinarith
    nlinarith

example {a b T : ℝ} (hab : |a| < b) {x : ℝ → ℝ}
    (hx : (filippov fun v : ℝ => a - b * Real.sign v).IsSolutionOn x (Icc 0 T)) :
    ∀ t ∈ Icc 0 T, |x t| ≤ max (|x 0| - (b - |a|) * t) 0 := by
  intro t ht
  obtain ⟨hac, hd⟩ := (isSolutionOn_iff_ae_hasDerivAt ordConnected_Icc).1 hx
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hu : AbsolutelyContinuousOnInterval (fun s => |x s|) 0 T := by
    simpa [Real.norm_eq_abs] using (hac 0 T hT le_rfl).norm
  have key := hu.le_max_sub_of_deriv_le_neg (c := b - |a|) (by linarith) ?_ t ht
  · simpa using key
  filter_upwards [hd] with s hs hsI hpos
  obtain ⟨w, hwF, hw⟩ := hs (Ioo_subset_Icc_self hsI)
  have hne : x s ≠ 0 := abs_pos.1 hpos
  have hF : filippovMap (fun v : ℝ => a - b * Real.sign v) (x s) = {a - b * Real.sign (x s)} := by
    refine filippovMap_eq_singleton_of_continuousAt ?_
    refine (continuousAt_const (y := a - b * Real.sign (x s))).congr ?_
    rcases hne.lt_or_gt with h | h
    · filter_upwards [Iio_mem_nhds h] with y hy
      rw [Real.sign_of_neg h, Real.sign_of_neg hy]
    · filter_upwards [Ioi_mem_nhds h] with y hy
      rw [Real.sign_of_pos h, Real.sign_of_pos hy]
  have hw' : w = a - b * Real.sign (x s) := by
    have : w ∈ filippovMap (fun v : ℝ => a - b * Real.sign v) (x s) := hwF
    rwa [hF, mem_singleton_iff] at this
  have ha := neg_abs_le a
  have ha' := le_abs_self a
  rcases hne.lt_or_gt with h | h
  · have hdx : HasDerivAt (fun s => |x s|) (-1 * w) s := (hasDerivAt_abs_neg h).comp s hw
    rw [hdx.deriv, hw', Real.sign_of_neg h]
    linarith
  · have hdx : HasDerivAt (fun s => |x s|) (1 * w) s := (hasDerivAt_abs_pos h).comp s hw
    rw [hdx.deriv, hw', Real.sign_of_pos h]
    linarith

/-! ## Generalized gradients and regularity -/

-- The generalized gradient of the absolute value at `0` is the segment `[-1, 1]`: its generalized
-- directional derivative at `0` is `v ↦ |v|`, and `ζ v ≤ |v|` for every `v` exactly when
-- `|ζ| ≤ 1`.
-- Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
-- Example 13.
example : clarkeGradient (fun y : ℝ => |y|) 0 = Icc (-1) 1 := by
  have hL : LipschitzOnWith 1 (fun y : ℝ => |y|) univ :=
    (LipschitzWith.of_dist_le_mul fun a b => by
      simpa [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub a b).lipschitzOnWith
  have hdd : ∀ v : ℝ, clarkeDirDeriv (fun y : ℝ => |y|) 0 v = |v| := by
    intro v
    refine le_antisymm ?_ ?_
    · simpa [Real.norm_eq_abs] using
        (le_abs_self _).trans (abs_clarkeDirDeriv_le univ_mem hL v)
    · refine le_clarkeDirDeriv_of_tendsto univ_mem hL tendsto_const_nhds tendsto_id ?_
      filter_upwards [self_mem_nhdsWithin] with h hh
      have hh' : 0 < h := hh
      simp [abs_mul, abs_of_pos hh', hh'.ne']
  ext ζ
  simp only [mem_clarkeGradient_iff, hdd, Real.inner_apply, mem_Icc]
  constructor
  · intro h
    have h1 := h 1
    have h2 := h (-1)
    norm_num at h1 h2
    constructor <;> linarith
  · rintro ⟨h1, h2⟩ v
    rcases le_total 0 v with hv | hv
    · rw [abs_of_nonneg hv]
      nlinarith
    · rw [abs_of_nonpos hv]
      nlinarith

-- The function `y ↦ -|y|` is not regular at `0`: its right derivative at `0` in the direction `1`
-- is `-1`, while its generalized directional derivative there is at least `1`, as the quotients
-- based at `y = -h` show.
-- Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
-- Example 15.
example : ¬ IsClarkeRegularAt (fun y : ℝ => -|y|) 0 := by
  intro hreg
  have hL : LipschitzOnWith 1 (fun y : ℝ => -|y|) univ :=
    (LipschitzWith.of_dist_le_mul fun a b => by
      simpa [Real.dist_eq, abs_sub_comm] using abs_abs_sub_abs_le_abs_sub b a).lipschitzOnWith
  have hlim : Tendsto (fun h : ℝ => (-|0 + h • (1 : ℝ)| - -|(0 : ℝ)|) / h) (𝓝[>] 0)
      (𝓝 (-1)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh' : 0 < h := hh
    simp [abs_of_pos hh', hh'.ne']
  have heq := tendsto_nhds_unique (hreg 1) hlim
  have hge : (1 : ℝ) ≤ clarkeDirDeriv (fun y : ℝ => -|y|) 0 1 := by
    have hy : Tendsto (fun h : ℝ => -h) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((tendsto_id (x := 𝓝[>] (0 : ℝ))).mono_right nhdsWithin_le_nhds).neg
    refine le_clarkeDirDeriv_of_tendsto univ_mem hL hy tendsto_id ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh' : 0 < h := hh
    simp [abs_of_pos hh', hh'.ne']
  linarith

/-- Away from `0`, the derivative of `y ↦ y ^ 2 sin (1 / y)`. -/
theorem hasDerivAt_sq_mul_sin_inv {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (fun y : ℝ => y ^ 2 * Real.sin y⁻¹)
      (2 * y * Real.sin y⁻¹ - Real.cos y⁻¹) y := by
  have h := (hasDerivAt_pow 2 y).mul ((hasDerivAt_inv hy).sin)
  convert h using 1
  field_simp
  ring

/-- The function `y ↦ y ^ 2 sin (1 / y)` has derivative `0` at `0`. -/
theorem hasDerivAt_sq_mul_sin_inv_zero : HasDerivAt (fun y : ℝ => y ^ 2 * Real.sin y⁻¹) 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine squeeze_zero_norm (fun t => ?_) (tendsto_norm_zero.mono_left nhdsWithin_le_nhds)
  simp only [zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, inv_zero,
    Real.sin_zero, mul_zero, sub_zero, smul_eq_mul, norm_mul, norm_inv, norm_pow]
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · have := Real.abs_sin_le_one t⁻¹
    rw [Real.norm_eq_abs] at *
    calc |t|⁻¹ * (|t| ^ 2 * ‖Real.sin t⁻¹‖) ≤ |t|⁻¹ * (|t| ^ 2 * 1) := by
          gcongr; simpa using this
      _ = |t| := by field_simp

-- The function `y ↦ y ^ 2 sin (1 / y)` is differentiable everywhere with derivative `0` at `0`,
-- yet its generalized gradient at `0` is `[-1, 1]`: the derivative `2 y sin (1 / y) - cos (1 / y)`
-- takes the values `1` and `-1` arbitrarily close to `0`, and is bounded by `1 + 2 r` on the ball
-- of radius `r`.
-- Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
-- Example 14.
example : clarkeGradient (fun y : ℝ => y ^ 2 * Real.sin y⁻¹) 0 = Icc (-1) 1 := by
  set f := fun y : ℝ => y ^ 2 * Real.sin y⁻¹ with hf
  set f' := fun y : ℝ => if y = 0 then 0 else 2 * y * Real.sin y⁻¹ - Real.cos y⁻¹
  have hd : ∀ y, HasDerivAt f (f' y) y := fun y => by
    by_cases hy : y = 0
    · subst hy; simpa [f'] using hasDerivAt_sq_mul_sin_inv_zero
    · simpa [f', hy] using hasDerivAt_sq_mul_sin_inv hy
  have hbd : ∀ r : ℝ, 0 ≤ r → ∀ y ∈ closedBall (0 : ℝ) r, ‖f' y‖₊ ≤ (1 + 2 * r).toNNReal := by
    intro r hr y hy
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (by positivity)]
    rw [mem_closedBall, Real.dist_eq, sub_zero] at hy
    simp only [f']
    split_ifs
    · simp only [norm_zero]; positivity
    · rw [Real.norm_eq_abs]
      calc |2 * y * Real.sin y⁻¹ - Real.cos y⁻¹| ≤ |2 * y * Real.sin y⁻¹| + |Real.cos y⁻¹| :=
            abs_sub _ _
        _ ≤ 2 * r * 1 + 1 := by
            gcongr
            · rw [abs_mul, abs_mul, abs_two]
              gcongr
              exact Real.abs_sin_le_one _
            · exact Real.abs_cos_le_one _
        _ = 1 + 2 * r := by ring
  have hL : ∀ r : ℝ, 0 < r → LipschitzOnWith (1 + 2 * r).toNNReal f (closedBall 0 r) :=
    fun r hr => (convex_closedBall 0 r).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun y _ => (hd y).hasDerivWithinAt) (hbd r hr.le)
  apply Subset.antisymm
  · intro ζ hζ
    have hle : ∀ r : ℝ, 0 < r → |ζ| ≤ 1 + 2 * r := fun r hr => by
      have := clarkeGradient_subset_closedBall (closedBall_mem_nhds 0 hr) (hL r hr) hζ
      rw [mem_closedBall, Real.dist_eq, sub_zero, Real.coe_toNNReal _ (by positivity)] at this
      exact this
    have : |ζ| ≤ 1 := le_of_forall_pos_lt_add fun ε hε => by
      have := hle (ε / 4) (by positivity); linarith
    exact abs_le.1 this
  · have hU := closedBall_mem_nhds (0 : ℝ) one_pos
    have hg : ∀ y, HasGradientAt f (f' y) y := fun y => (hd y).hasGradientAt'
    have hs : ∀ m : ℕ, Real.sin (m * (2 * Real.pi)) = 0 := fun m => by
      rw [show (m : ℝ) * (2 * Real.pi) = ((2 * m : ℕ) : ℝ) * Real.pi by push_cast; ring]
      exact Real.sin_nat_mul_pi _
    have h1 : (1 : ℝ) ∈ clarkeGradient f 0 := by
      refine mem_clarkeGradient_of_tendsto_gradient (l := atTop)
        (y := fun n : ℕ => (((n : ℝ) * (2 * Real.pi) + Real.pi))⁻¹) hU (hL 1 one_pos) ?_
        (fun n => hg _) ?_
      · exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _
          (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)))
      · refine tendsto_const_nhds.congr fun n => ?_
        have hpos : (0 : ℝ) < n * (2 * Real.pi) + Real.pi := by positivity
        simp [f', hpos.ne', Real.sin_add_pi, Real.cos_add_pi, hs, Real.cos_nat_mul_two_pi]
    have h2 : (-1 : ℝ) ∈ clarkeGradient f 0 := by
      refine mem_clarkeGradient_of_tendsto_gradient (l := atTop)
        (y := fun n : ℕ => (((n + 1 : ℕ) : ℝ) * (2 * Real.pi))⁻¹) hU (hL 1 one_pos) ?_
        (fun n => hg _) ?_
      · exact tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop.comp
          (tendsto_add_atTop_nat 1)).atTop_mul_const (by positivity))
      · refine tendsto_const_nhds.congr fun n => ?_
        have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) := by positivity
        simp only [f', inv_ne_zero hpos.ne', inv_inv, hs, Real.cos_nat_mul_two_pi, ite_false]
        ring
    rw [← segment_eq_Icc (by norm_num)]
    exact convex_clarkeGradient.segment_subset h2 h1

/-- The plane. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- The linear forms `y 0`, `-y 0`, `y 1`, `-y 1`: the square `[-1, 1] ^ 2` is where all four are
at most `1`. -/
noncomputable def squareSide (i : Fin 4) : E2 →L[ℝ] ℝ :=
  (![1, -1, 1, -1] i : ℝ) • (EuclideanSpace.proj (![0, 0, 1, 1] i : Fin 2) : E2 →L[ℝ] ℝ)

/-- The first two sides of the square are `y 0` and `-y 0`. -/
theorem squareSide_apply_zero_one (y : E2) :
    squareSide 0 y = y 0 ∧ squareSide 1 y = -y 0 := by
  simp [squareSide]

/-- The last two sides of the square are `y 1` and `-y 1`. -/
theorem squareSide_apply_two_three (y : E2) :
    squareSide 2 y = y 1 ∧ squareSide 3 y = -y 1 := by
  simp [squareSide]

/-- Each distance `1 - squareSide i y` to a side of the square is `1`-Lipschitz. -/
theorem lipschitzOnWith_one_sub_squareSide (i : Fin 4) :
    LipschitzOnWith 1 (fun y : E2 => 1 - squareSide i y) univ := by
  refine (LipschitzWith.of_dist_le_mul fun a b => ?_).lipschitzOnWith
  rw [Real.dist_eq, show 1 - squareSide i a - (1 - squareSide i b) = -squareSide i (a - b) by
    simp, abs_neg, NNReal.coe_one, one_mul, dist_eq_norm]
  have h : ‖squareSide i‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
    fin_cases i <;>
    simp [squareSide, Real.norm_eq_abs] <;>
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y _
  simpa [Real.norm_eq_abs] using (squareSide i).le_of_opNorm_le h (a - b)

-- The distance to the boundary of the square `[-1, 1] ^ 2` is the minimum of the four distances
-- `1 - y 0`, `1 + y 0`, `1 - y 1`, `1 + y 1`.  Its only Clarke critical point is the center: at
-- `p ≠ 0` every active side `i` has `squareSide i p ≥ max |p 0| |p 1| > 0`, so the generalized
-- gradient lies in the closed half-space `⟪ζ, p⟫ ≤ -max |p 0| |p 1|`, which misses `0`.
-- Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
-- Example 16.
example (p : E2) : IsClarkeCritical (fun y : E2 => ⨅ i, 1 - squareSide i y) p ↔ p = 0 := by
  have hL := lipschitzOnWith_iInf (f := fun i y => 1 - squareSide i y) (U := univ)
    lipschitzOnWith_one_sub_squareSide
  constructor
  · intro hc
    by_contra hp
    set c := max |p 0| |p 1|
    have hcpos : 0 < c := by
      by_contra h0
      have h0 : c ≤ 0 := not_lt.1 h0
      apply hp
      ext i
      fin_cases i
      · simpa using abs_nonpos_iff.1 ((le_max_left _ _).trans h0)
      · simpa using abs_nonpos_iff.1 ((le_max_right _ _).trans h0)
    have hsub := clarkeGradient_iInf_subset (f := fun i y => 1 - squareSide i y) univ_mem
      (fun i => lipschitzOnWith_one_sub_squareSide i) hc
    have hH : closedConvexHull ℝ (⋃ i ∈ {i | 1 - squareSide i p = ⨅ j, 1 - squareSide j p},
        clarkeGradient (fun y => 1 - squareSide i y) p) ⊆ {ζ : E2 | inner ℝ ζ p ≤ -c} := by
      have hset : {ζ : E2 | inner ℝ ζ p ≤ -c} = {ζ | innerSL ℝ p ζ ≤ -c} := by
        ext ζ; simp [real_inner_comm]
      refine closedConvexHull_min ?_ ?_ ?_
      · intro ζ hζ
        simp only [mem_iUnion, mem_ofPred_eq, exists_prop] at hζ
        obtain ⟨i, hi, hζ⟩ := hζ
        have hd : HasStrictFDerivAt (fun y => 1 - squareSide i y) (-squareSide i) p :=
          (squareSide i).hasStrictFDerivAt.const_sub 1
        have h1 := (mem_clarkeGradient_iff.1 hζ) p
        rw [clarkeDirDeriv_eq_of_hasStrictFDerivAt hd] at h1
        have hge : ∀ j, squareSide j p ≤ squareSide i p := fun j => by
          have := ciInf_le (Finite.bddBelow_range fun j => 1 - squareSide j p) j
          rw [← hi] at this
          linarith
        have h0 := hge 0
        have h1' := hge 1
        have h2 := hge 2
        have h3 := hge 3
        obtain ⟨a0, a1⟩ := squareSide_apply_zero_one p
        obtain ⟨a2, a3⟩ := squareSide_apply_two_three p
        rw [a0] at h0
        rw [a1] at h1'
        rw [a2] at h2
        rw [a3] at h3
        have hc0 : |p 0| ≤ squareSide i p := abs_le'.2 ⟨h0, h1'⟩
        have hc1 : |p 1| ≤ squareSide i p := abs_le'.2 ⟨h2, h3⟩
        rw [mem_ofPred_eq]
        have : c ≤ squareSide i p := max_le hc0 hc1
        simp only [neg_apply] at h1
        linarith
      · rw [hset]; exact convex_halfSpace_le (innerSL ℝ p).toLinearMap.isLinear _
      · exact isClosed_le (continuous_id.inner continuous_const) continuous_const
    have := hH hsub
    simp only [mem_ofPred_eq, inner_zero_left] at this
    linarith
  · rintro rfl
    refine IsLocalMax.isClarkeCritical (Filter.Eventually.of_forall fun y => ?_) univ_mem hL
    have h0 : (⨅ i, 1 - squareSide i (0 : E2)) = 1 := by simp
    simp only [h0]
    rcases le_total 0 (y 0) with h | h
    · refine (ciInf_le (Finite.bddBelow_range _) 0).trans ?_
      have := (squareSide_apply_zero_one y).1
      linarith
    · refine (ciInf_le (Finite.bddBelow_range _) 1).trans ?_
      have := (squareSide_apply_zero_one y).2
      linarith

/-! ## The nonsmooth harmonic oscillator -/

/-- The inner product on the plane in coordinates. -/
theorem inner_euclideanSpace_fin_two (a b : E2) : inner ℝ a b = a 0 * b 0 + a 1 * b 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- `sign ∘ g` is continuous where the continuous function `g` does not vanish. -/
theorem continuousAt_sign_comp {g : E2 → ℝ} (hg : Continuous g) {x : E2} (hx : g x ≠ 0) :
    ContinuousAt (fun y => Real.sign (g y)) x := by
  rcases hx.lt_or_gt with h | h
  · refine continuousAt_const.congr (?_ : (fun _ => (-1 : ℝ)) =ᶠ[𝓝 x] _)
    filter_upwards [hg.continuousAt.eventually (gt_mem_nhds h)] with y hy
    rw [Real.sign_of_neg hy]
  · refine continuousAt_const.congr (?_ : (fun _ => (1 : ℝ)) =ᶠ[𝓝 x] _)
    filter_upwards [hg.continuousAt.eventually (lt_mem_nhds h)] with y hy
    rw [Real.sign_of_pos hy]

/-- Where a coordinate of a planar field is continuous, every element of the Filippov map has that
coordinate. -/
theorem coord_eq_of_mem_filippovMap {X : E2 → E2} {x v : E2} (i : Fin 2) (hv : v ∈ filippovMap X x)
    (hc : ContinuousAt (fun y => X y i) x) : v i = X x i := by
  have h := image_filippovMap_subset (EuclideanSpace.proj i) X x ⟨v, hv, rfl⟩
  rw [show (fun y => (EuclideanSpace.proj i : E2 →L[ℝ] ℝ) (X y)) = fun y => X y i from rfl,
    filippovMap_eq_singleton_of_continuousAt hc] at h
  simpa using h

/-- The energy `|y 0| + y 1 ^ 2 / 2` of the nonsmooth harmonic oscillator is convex. -/
theorem convexOn_oscillatorEnergy : ConvexOn ℝ univ (fun y : E2 => |y 0| + y 1 ^ 2 / 2) := by
  have h1 : ConvexOn ℝ univ (fun y : E2 => |y 0|) :=
    (convexOn_norm convex_univ).comp_linearMap
      (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).toLinearMap
  have h2 : ConvexOn ℝ univ (fun y : E2 => y 1 ^ 2 / 2) := by
    have := ((Even.convexOn_pow (n := 2) even_two).comp_linearMap
      (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ).toLinearMap).smul (c := (1 / 2 : ℝ))
      (by norm_num)
    convert this using 1
    · simp
    · funext y
      simp only [Function.comp_apply, smul_eq_mul]
      ring_nf
      rfl
  exact h1.add h2

/-- Generalized gradients of the oscillator energy: `(s, x 1)` with `|s| ≤ 1` and `s x 0 = |x 0|`.
-/
theorem mem_clarkeGradient_oscillatorEnergy {x : E2} {s : ℝ} (hs : |s| ≤ 1)
    (hsx : s * x 0 = |x 0|) :
    !₂[s, x 1] ∈ clarkeGradient (fun y : E2 => |y 0| + y 1 ^ 2 / 2) x := by
  rw [convexOn_oscillatorEnergy.clarkeGradient_eq_proximalSubdifferential,
    convexOn_oscillatorEnergy.mem_proximalSubdifferential_iff]
  intro y
  rw [inner_euclideanSpace_fin_two]
  simp only [PiLp.sub_apply]
  have h1 : s * y 0 ≤ |y 0| := (le_abs_self _).trans (by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hs)
  simp
  nlinarith [sq_nonneg (y 1 - x 1)]

/-- `sign x * x = |x|`. -/
theorem sign_mul_self_eq_abs (x : ℝ) : Real.sign x * x = |x| := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [Real.sign_of_neg h, abs_of_neg h]; ring
  · simp
  · rw [Real.sign_of_pos h, abs_of_pos h]; ring

/-- `|sign x| ≤ 1`. -/
theorem abs_sign_le_one (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases Real.sign_apply_eq x with h | h | h <;> simp [h]

/-- For the oscillator with friction `k ≥ 0`, the set-valued Lie derivative of the energy along the
Filippov map is nonpositive. -/
theorem nonpos_of_mem_setValuedLieDerivative_oscillator {k : ℝ} (hk : 0 ≤ k) (x : E2) {a : ℝ}
    (ha : a ∈ setValuedLieDerivative
      (filippovMap fun y : E2 => !₂[y 1, -Real.sign (y 0) - k * Real.sign (y 1)])
      (fun y : E2 => |y 0| + y 1 ^ 2 / 2) x) : a ≤ 0 := by
  obtain ⟨v, hv, hζ⟩ := ha
  have hc1 : Continuous fun y : E2 => y 1 := (EuclideanSpace.proj (1 : Fin 2)).continuous
  have hc0 : Continuous fun y : E2 => y 0 := (EuclideanSpace.proj (0 : Fin 2)).continuous
  have hv0 : v 0 = x 1 := coord_eq_of_mem_filippovMap 0 hv (by simpa using hc1.continuousAt)
  rcases eq_or_ne (x 0) 0 with hx0 | hx0
  · have hp := hζ _ (mem_clarkeGradient_oscillatorEnergy (s := 1) (by simp) (by simp [hx0]))
    have hm := hζ _ (mem_clarkeGradient_oscillatorEnergy (s := -1) (by simp) (by simp [hx0]))
    rw [inner_euclideanSpace_fin_two] at hp hm
    simp only [hv0] at hp hm
    simp only [Fin.isValue, Matrix.cons_val_zero, one_mul, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, neg_mul] at hp hm
    have h1 : x 1 = 0 := by linarith
    rw [h1] at hp
    linarith
  · have h := hζ _ (mem_clarkeGradient_oscillatorEnergy (s := Real.sign (x 0)) (abs_sign_le_one _)
      (sign_mul_self_eq_abs _))
    rw [inner_euclideanSpace_fin_two] at h
    simp only [hv0] at h
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
    rcases eq_or_ne (x 1) 0 with hx1 | hx1
    · rw [← h, hx1]; simp
    · have hv1 : v 1 = -Real.sign (x 0) - k * Real.sign (x 1) := by
        have hc : ContinuousAt (fun y : E2 => -Real.sign (y 0) - k * Real.sign (y 1)) x :=
          (continuousAt_sign_comp hc0 hx0).fun_neg.fun_sub
            ((continuousAt_sign_comp hc1 hx1).const_mul k)
        have := coord_eq_of_mem_filippovMap 1 hv (by simpa using hc)
        simpa using this
      rw [← h, hv1]
      have := sign_mul_self_eq_abs (x 1)
      nlinarith [abs_nonneg (x 1)]

-- The nonsmooth harmonic oscillator `ẋ₀ = x₁`, `ẋ₁ = -sign x₀ - k sign x₁` with friction `k ≥ 0`
-- (`k = 0` is the undamped oscillator).  The energy `|x₀| + x₁ ^ 2 / 2` is convex, hence regular,
-- and its set-valued Lie derivative along the Filippov map is nonpositive, so the origin is
-- strongly stable for the Filippov solutions.
-- Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
-- Example 3.
example {k : ℝ} (hk : 0 ≤ k) :
    (filippov fun y : E2 => !₂[y 1, -Real.sign (y 0) - k * Real.sign (y 1)]).StronglyStable 0 := by
  refine IsNonsmoothLyapunovFunctionOn.stronglyStable (f := fun y : E2 => |y 0| + y 1 ^ 2 / 2)
    (D := univ) ⟨isOpen_univ, mem_univ _, convexOn_oscillatorEnergy.locallyLipschitzOn isOpen_univ,
    fun y _ => convexOn_oscillatorEnergy.isClarkeRegularAt, by simp, fun y _ hy => ?_,
    fun y _ c hc => nonpos_of_mem_setValuedLieDerivative_oscillator hk y hc⟩
  have : y 0 ≠ 0 ∨ y 1 ≠ 0 := by
    by_contra h
    simp only [not_or, ne_eq, not_not] at h
    exact hy (by ext i; fin_cases i <;> simp [h.1, h.2])
  rcases this with h | h
  · have := abs_pos.2 h; positivity
  · have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; positivity

/-- For friction `k ≥ 1`, every point `(c, 0)` with `c > 0` is a Filippov equilibrium of the
oscillator. -/
theorem zero_mem_filippovMap_oscillator {k : ℝ} (hk : 1 ≤ k) {c : ℝ} (hc : 0 < c) :
    (0 : E2) ∈ filippovMap (fun y : E2 => !₂[y 1, -Real.sign (y 0) - k * Real.sign (y 1)])
      !₂[c, 0] := by
  set X := fun y : E2 => !₂[y 1, -Real.sign (y 0) - k * Real.sign (y 1)]
  set x : E2 := !₂[c, 0]
  have hc0 : Continuous fun y : E2 => y 0 := (EuclideanSpace.proj (0 : Fin 2)).continuous
  have hc1 : Continuous fun y : E2 => y 1 := (EuclideanSpace.proj (1 : Fin 2)).continuous
  rw [mem_filippovMap_iff]
  intro A hA
  obtain ⟨U, hU, T, hT, rfl⟩ := mem_inf_iff.1 hA
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
  -- points of `U ∩ T` with `y 0 > 0` and `y 1` of either sign and small
  have hpt : ∀ δ > (0 : ℝ), ∀ s : ℝ, s = 1 ∨ s = -1 →
      ∃ y ∈ U ∩ T, 0 < y 0 ∧ 0 < s * y 1 ∧ |y 1| < δ := by
    intro δ hδ s hs
    set r := min (ε / 2) (min δ c) / 2
    have hr : 0 < r := by positivity
    set z : E2 := !₂[c, s * r]
    have hW : {y : E2 | 0 < y 0 ∧ 0 < s * y 1 ∧ |y 1| < δ} ∩ ball x ε ∈ 𝓝 z := by
      refine inter_mem (IsOpen.mem_nhds ?_ ?_) (isOpen_ball.mem_nhds ?_)
      · have h1 : IsOpen {y : E2 | 0 < y 0} := isOpen_lt continuous_const hc0
        have h2 : IsOpen {y : E2 | 0 < s * y 1} := isOpen_lt continuous_const
          (continuous_const.mul hc1)
        have h3 : IsOpen {y : E2 | |y 1| < δ} := isOpen_lt (continuous_abs.comp hc1)
          continuous_const
        simpa only [ofPred_and] using h1.inter (h2.inter h3)
      · have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
        refine ⟨by simpa [z] using hc, by simp [z, ← mul_assoc, hs2, hr], ?_⟩
        have : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
        simp only [z]
        simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one, abs_mul, this,
          abs_of_pos hr, one_mul, gt_iff_lt]
        have : r < δ := by
          have := min_le_right (ε / 2) (min δ c)
          have := min_le_left δ c
          simp only [r]; linarith
        exact this
      · have : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
        rw [mem_ball, EuclideanSpace.dist_eq]
        simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, dist_self, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, dist_zero_right, norm_mul, Real.norm_eq_abs, this, abs_of_pos hr,
          one_mul, zero_add, z, x]
        have : r < ε := by
          have := min_le_left (ε / 2) (min δ c); simp only [r]; linarith
        rw [Real.sqrt_sq hr.le]; exact this
    have := nhds_inf_ae_neBot (volume : Measure E2) z
    obtain ⟨y, ⟨hyW, hyB⟩, hyT⟩ := Filter.nonempty_of_mem (inter_mem_inf hW hT)
    exact ⟨y, ⟨hεU hyB, hyT⟩, hyW⟩
  -- closedness: points of the hull arbitrarily near `0`
  rw [← isClosed_closedConvexHull.closure_eq, Metric.mem_closure_iff]
  intro η hη
  obtain ⟨y, hyA, hy0, hy1, hyδ⟩ := hpt η hη 1 (Or.inl rfl)
  obtain ⟨y', hyA', hy0', hy1', hyδ'⟩ := hpt η hη (-1) (Or.inr rfl)
  simp only [one_mul] at hy1
  have hy1n : y' 1 < 0 := by linarith
  have hk0 : 0 < k := by linarith
  set l := (k - 1) / (2 * k)
  have hl0 : 0 ≤ l := div_nonneg (by linarith) (by positivity)
  have hl1 : l ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hP : X y = !₂[y 1, -1 - k] := by
    simp [X, Real.sign_of_pos hy0, Real.sign_of_pos hy1]
  have hQ : X y' = !₂[y' 1, -1 + k] := by
    simp [X, Real.sign_of_pos hy0', Real.sign_of_neg hy1n]
  have hmem := convex_closedConvexHull (𝕜 := ℝ) (s := X '' (U ∩ T))
    (subset_closedConvexHull ⟨y, hyA, rfl⟩) (subset_closedConvexHull ⟨y', hyA', rfl⟩) hl0
    (sub_nonneg.2 hl1) (add_sub_cancel l 1)
  refine ⟨_, hmem, ?_⟩
  rw [hP, hQ, dist_comm, dist_zero_right, EuclideanSpace.norm_eq]
  have hsec : l * (-1 - k) + (1 - l) * (-1 + k) = 0 := by
    simp only [l]; field_simp; ring
  simp only [Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs,
    sq_abs, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    hsec, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, gt_iff_lt]
  rw [Real.sqrt_sq_eq_abs]
  calc |l * y 1 + (1 - l) * y' 1| ≤ l * |y 1| + (1 - l) * |y' 1| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hl0, abs_of_nonneg (sub_nonneg.2 hl1)]
    _ < l * η + (1 - l) * η := by
        rcases eq_or_lt_of_le hl0 with h | h
        · rw [← h]; simpa using hyδ'
        · have := mul_lt_mul_of_pos_left hyδ h
          nlinarith [mul_le_mul_of_nonneg_left hyδ'.le (sub_nonneg.2 hl1)]
    _ = η := by ring

-- With friction `k ≥ 1` the origin is not strongly asymptotically stable: at `(c, 0)`, `c > 0`,
-- the Filippov map contains `0`, because the dry friction `k` can balance the restoring force `1`.
-- So every `(c, 0)` is an equilibrium, and constant solutions start arbitrarily near the origin.
-- Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
-- Example 3.
example {k : ℝ} (hk : 1 ≤ k) :
    ¬ (filippov fun y : E2 =>
      !₂[y 1, -Real.sign (y 0) - k * Real.sign (y 1)]).StronglyAsymptoticallyStable 0 := by
  rintro ⟨-, δ, hδ, h⟩
  set c := δ / 2
  have hc : 0 < c := half_pos hδ
  have heq : (filippov fun y : E2 => !₂[y 1, -Real.sign (y 0) - k * Real.sign (y 1)]).IsEquilibrium
      !₂[c, 0] := zero_mem_filippovMap_oscillator hk hc
  have hlim := h _ (isSolutionOn_const heq _) (by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_sq hc.le, c]; linarith)
  have := tendsto_nhds_unique (tendsto_const_nhds (x := (!₂[c, 0] : E2))) hlim
  have h0 := congrArg (fun v : E2 => v 0) this
  simp at h0
  linarith

/-! ## Proximal subdifferentials -/

-- The proximal subdifferential of `|y|` is `[-1, 1]` at `0`, `{1}` for `y > 0` and `{-1}` for
-- `y < 0`.  The function is convex, so the proximal subgradients at `0` are the slopes `ζ` with
-- `ζ y ≤ |y|` for all `y`.
-- Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
-- Example 17.
example : proximalSubdifferential (fun y : ℝ => |y|) 0 = Icc (-1) 1 := by
  have hc : ConvexOn ℝ univ (fun y : ℝ => |y|) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb _ => ?_⟩
    simp only [smul_eq_mul]
    calc |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
      _ = a * |x| + b * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  ext ζ
  rw [hc.mem_proximalSubdifferential_iff]
  simp only [abs_zero, sub_zero, zero_add, Real.inner_apply, mem_Icc]
  constructor
  · intro h
    have h1 := h 1
    have h2 := h (-1)
    simp only [mul_one, abs_one, mul_neg, abs_neg] at h1 h2
    constructor <;> linarith
  · rintro ⟨h1, h2⟩ y
    calc ζ * y ≤ |ζ * y| := le_abs_self _
      _ = |ζ| * |y| := abs_mul _ _
      _ ≤ 1 * |y| := mul_le_mul_of_nonneg_right (abs_le.2 ⟨h1, h2⟩) (abs_nonneg _)
      _ = |y| := one_mul _

-- Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
-- Example 17.
example {x : ℝ} (hx : 0 < x) : proximalSubdifferential (fun y : ℝ => |y|) x = {1} := by
  rw [proximalSubdifferential_eq_singleton_of_contDiffAt (contDiffAt_abs hx.ne'),
    (hasDerivAt_abs_pos hx).hasGradientAt'.gradient]

-- Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
-- Example 17.
example {x : ℝ} (hx : x < 0) : proximalSubdifferential (fun y : ℝ => |y|) x = {-1} := by
  rw [proximalSubdifferential_eq_singleton_of_contDiffAt (contDiffAt_abs hx.ne),
    (hasDerivAt_abs_neg hx).hasGradientAt'.gradient]

-- The proximal subdifferential of `-|y|` is empty at `0`: a parabola under the graph near `0`
-- would need slope at most `-1` from the right and at least `1` from the left.  For `y ≠ 0` it is
-- `{-sign y}`.  So `∂_P (-f)` and `-∂_P f` differ, and the proximal subdifferential of `-|y|` at
-- `0` differs from its generalized gradient `[-1, 1]`.
-- Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
-- Example 17.
example : proximalSubdifferential (fun y : ℝ => -|y|) 0 = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun ζ ⟨σ, h⟩ => ?_
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 h
  set t := min (δ / 2) (1 / (2 * (|σ| + 1)))
  have ht0 : 0 < t := lt_min (by positivity) (by positivity)
  have htδ : t < δ := (min_le_left _ _).trans_lt (by linarith)
  have htσ : t * (2 * (|σ| + 1)) ≤ 1 := by
    have := min_le_right (δ / 2) (1 / (2 * (|σ| + 1)))
    rwa [le_div_iff₀ (by positivity)] at this
  have h1 := hball (y := t) (by rw [Real.dist_eq, sub_zero, abs_of_pos ht0]; exact htδ)
  have h2 := hball (y := -t) (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos ht0]; exact htδ)
  simp only [abs_zero, neg_zero, sub_zero, zero_add, Real.inner_apply, Real.norm_eq_abs,
    abs_neg, abs_of_pos ht0] at h1 h2
  have hs : σ ≤ |σ| := le_abs_self σ
  nlinarith

-- Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
-- Example 17.
example {x : ℝ} (hx : 0 < x) : proximalSubdifferential (fun y : ℝ => -|y|) x = {-1} := by
  rw [proximalSubdifferential_eq_singleton_of_contDiffAt (contDiffAt_abs hx.ne').neg,
    (show HasDerivAt (fun y : ℝ => -|y|) (-1) x from
      (hasDerivAt_abs_pos hx).neg).hasGradientAt'.gradient]

-- Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
-- Example 17.
example {x : ℝ} (hx : x < 0) : proximalSubdifferential (fun y : ℝ => -|y|) x = {1} := by
  rw [proximalSubdifferential_eq_singleton_of_contDiffAt (contDiffAt_abs hx.ne).neg,
    (show HasDerivAt (fun y : ℝ => -|y|) (-(-1)) x from
      (hasDerivAt_abs_neg hx).neg).hasGradientAt'.gradient, neg_neg]

-- The function `√|y|` is not Lipschitz near its minimizer `0`, where its generalized gradient is
-- not defined, but its proximal subdifferential there is all of `ℝ`: for every slope `ζ`,
-- `ζ y ≤ √|y|` when `ζ² |y| < 1`.  So `0` is a proximal critical point.
-- Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
-- Example 18.
example : proximalSubdifferential (fun y : ℝ => √|y|) 0 = univ := by
  refine eq_univ_of_forall fun ζ => ⟨0, Metric.eventually_nhds_iff.2
    ⟨1 / (ζ ^ 2 + 1), by positivity, fun y hy => ?_⟩⟩
  rw [Real.dist_eq, sub_zero, lt_div_iff₀ (by positivity)] at hy
  simp only [abs_zero, Real.sqrt_zero, sub_zero, zero_add, Real.inner_apply, zero_mul]
  have hs := Real.sq_sqrt (abs_nonneg y)
  have hs0 := Real.sqrt_nonneg |y|
  have hb : |ζ| * √|y| ≤ 1 := by
    have : (|ζ| * √|y|) ^ 2 ≤ 1 := by
      rw [mul_pow, hs, sq_abs]; nlinarith [abs_nonneg y, sq_nonneg ζ]
    nlinarith [abs_nonneg ζ, sq_nonneg (|ζ| * √|y| - 1)]
  calc ζ * y ≤ |ζ| * |y| := (le_abs_self _).trans (abs_mul _ _).le
    _ = (|ζ| * √|y|) * √|y| := by rw [mul_assoc, ← sq, hs]
    _ ≤ 1 * √|y| := mul_le_mul_of_nonneg_right hb hs0
    _ = √|y| := one_mul _

-- Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
-- Example 18.
example {x : ℝ} (hx : 0 < x) :
    proximalSubdifferential (fun y : ℝ => √|y|) x = {1 / (2 * √x)} := by
  rw [proximalSubdifferential_eq_singleton_of_contDiffAt
    ((contDiffAt_abs hx.ne').sqrt (abs_ne_zero.2 hx.ne')),
    ((hasDerivAt_abs_pos hx).sqrt (abs_ne_zero.2 hx.ne')).hasGradientAt'.gradient, abs_of_pos hx]

-- Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
-- Example 18.
example {x : ℝ} (hx : x < 0) :
    proximalSubdifferential (fun y : ℝ => √|y|) x = {-1 / (2 * √(-x))} := by
  rw [proximalSubdifferential_eq_singleton_of_contDiffAt
    ((contDiffAt_abs hx.ne).sqrt (abs_ne_zero.2 hx.ne)),
    ((hasDerivAt_abs_neg hx).sqrt (abs_ne_zero.2 hx.ne)).hasGradientAt'.gradient, abs_of_neg hx]
