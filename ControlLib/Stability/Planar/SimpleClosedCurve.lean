/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import ControlLib.Stability.Planar.WindingIntegral
import all ControlLib.Stability.Planar.WindingIntegral
public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
public import Architect

/-!
# Simple closed plane curves
-/

@[expose] public section

open Filter Set Topology
open scoped ComplexConjugate

/-- `φ` is a `C¹` closed curve with velocity `v ≠ 0` and period `T`, taking no value twice within a
period. -/
@[blueprint "def:isSimpleClosedCurve"
  (title := "Simple closed plane curve")
  (statement := /-- A continuously differentiable map $\varphi : \mathbb{R} \to \mathbb{C}$ with
    velocity $v$ is a \emph{simple closed curve} of period $T > 0$ when $v$ does not vanish,
    $\varphi(t + T) = \varphi(t)$ for all $t$, and $\varphi$ is injective on $[0, T)$. -/)]
structure IsSimpleClosedCurve
    (φ v : ℝ → ℂ)
    (T : ℝ) : Prop where
  /-- `v` is the velocity. -/
  hasDerivAt : ∀ t, HasDerivAt φ (v t) t
  /-- The velocity is continuous. -/
  continuous_velocity : Continuous v
  /-- The curve never stops. -/
  velocity_ne_zero : ∀ t, v t ≠ 0
  /-- The period is positive. -/
  period_pos : 0 < T
  /-- The curve closes after time `T`. -/
  periodic : Function.Periodic φ T
  /-- The curve takes no value twice within a period. -/
  injOn : InjOn φ (Ico 0 T)

namespace IsSimpleClosedCurve

variable {φ v : ℝ → ℂ} {T : ℝ}

private lemma continuous (h : IsSimpleClosedCurve φ v T) : Continuous φ :=
  continuous_iff_continuousAt.2 fun t => (h.hasDerivAt t).continuousAt

private lemma isC1Curve (h : IsSimpleClosedCurve φ v T) : IsC1Curve φ v 0 T :=
  ⟨h.period_pos.le, h.continuous.continuousOn, fun t _ => h.hasDerivAt t,
    h.continuous_velocity.continuousOn⟩

private lemma apply_zero (h : IsSimpleClosedCurve φ v T) : φ 0 = φ T := by
  simpa using (h.periodic 0).symm

private lemma periodic_velocity (h : IsSimpleClosedCurve φ v T) : Function.Periodic v T := by
  intro t
  have h1 := (h.hasDerivAt (t + T)).comp_add_const t T
  rw [show (fun x => φ (x + T)) = φ from funext h.periodic] at h1
  exact h1.unique (h.hasDerivAt t)

private lemma image_Icc (h : IsSimpleClosedCurve φ v T) : φ '' Icc 0 T = range φ := by
  simpa using h.periodic.image_Icc h.period_pos 0

/-- Two times with the same value differ by a multiple of the period. -/
private lemma exists_eq_add_zsmul (h : IsSimpleClosedCurve φ v T) {s t : ℝ} (hst : φ s = φ t) :
    ∃ n : ℤ, s = t + n * T := by
  have hmod r : φ (toIcoMod h.period_pos 0 r) = φ r := by
    rw [toIcoMod]; exact h.periodic.sub_zsmul_eq _
  have hmem r : toIcoMod h.period_pos 0 r ∈ Ico 0 T := by
    simpa using toIcoMod_mem_Ico h.period_pos 0 r
  have := h.injOn (hmem s) (hmem t) (by rw [hmod, hmod, hst])
  rw [toIcoMod, toIcoMod, zsmul_eq_mul, zsmul_eq_mul] at this
  refine ⟨toIcoDiv h.period_pos 0 s - toIcoDiv h.period_pos 0 t, ?_⟩
  push_cast
  linarith

/-- The curve does not come back to the normal segments drawn at its points, uniformly. -/
private lemma exists_forall_ne (h : IsSimpleClosedCurve φ v T) :
    ∃ ε₀ > 0, ∀ t s ε : ℝ, ε ≠ 0 → |ε| < ε₀ → φ t + ε * Complex.I * v t ≠ φ s := by
  /- By periodicity take `t ∈ [0, T]` and `|s - t| ≤ T / 2`. Suppose `φ s - φ t = ε i v t`.
  If `s` is far from `t`, then `φ s` and `φ t` are a definite distance `d` apart by compactness and
  injectivity, so `ε` is not small. If `s` is near `t`, the velocity between them has a positive
  component along `v t`, so the component of `φ - φ t` along `v t` is strictly increasing there. But
  it is zero both at `t` and at `s`, since `i v t` is normal to `v t`. Hence `s = t` and `ε = 0`. -/
  have hT := h.period_pos
  -- within time `η` of `t` the velocity has a positive component along `v t`
  obtain ⟨η, hη, hηO⟩ : ∃ η > 0, ∀ t ∈ Icc 0 T, ∀ r, |r - t| < η → 0 < (v r * conj (v t)).re := by
    -- the inequality is open in `(t, r)` and holds on the compact diagonal
    have hv := h.continuous_velocity
    have hO : IsOpen {p : ℝ × ℝ | 0 < (v p.2 * conj (v p.1)).re} :=
      isOpen_lt continuous_const (by fun_prop)
    obtain ⟨η, hη, hsub⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := T)).image
      (f := fun t => (t, t)) (by fun_prop)).exists_thickening_subset_open hO (by
        rintro _ ⟨t, -, rfl⟩
        change 0 < (v t * conj (v t)).re
        rw [Complex.mul_conj, Complex.ofReal_re]
        exact Complex.normSq_pos.2 (h.velocity_ne_zero t))
    refine ⟨η, hη, fun t ht r hr => ?_⟩
    have hmem : (t, r) ∈ Metric.thickening η ((fun t : ℝ => (t, t)) '' Icc 0 T) := by
      refine Metric.mem_thickening_iff.2 ⟨(t, t), ⟨t, ht, rfl⟩, ?_⟩
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa using hη, by simpa [Real.dist_eq] using hr⟩
    exact hsub hmem
  -- points whose times differ by at least `η` and at most half a period are at distance `≥ d`
  obtain ⟨d, hd, hfar⟩ : ∃ d > 0, ∀ p ∈ (Icc 0 T ×ˢ Icc (-T) (2 * T)) ∩
      {p : ℝ × ℝ | η ≤ |p.2 - p.1| ∧ |p.2 - p.1| ≤ T / 2}, d ≤ ‖φ p.2 - φ p.1‖ := by
    have hc := h.continuous
    have hcl : IsClosed {p : ℝ × ℝ | η ≤ |p.2 - p.1| ∧ |p.2 - p.1| ≤ T / 2} :=
      (isClosed_le (g := fun p : ℝ × ℝ => |p.2 - p.1|) continuous_const (by fun_prop)).inter
        (isClosed_le (f := fun p : ℝ × ℝ => |p.2 - p.1|) (by fun_prop) continuous_const)
    refine ((isCompact_Icc.prod isCompact_Icc).inter_right hcl).exists_forall_le'
      (f := fun p : ℝ × ℝ => ‖φ p.2 - φ p.1‖) (Continuous.continuousOn (by fun_prop))
      fun p hp => norm_pos_iff.2 (sub_ne_zero.2 fun he => ?_)
    -- equal values would make the times differ by a multiple `n T`, hence `n = 0`
    obtain ⟨n, hn⟩ := h.exists_eq_add_zsmul he
    obtain ⟨hη_le, hle_half⟩ := hp.2
    rw [hn, add_sub_cancel_left, abs_mul, abs_of_pos hT] at hη_le hle_half
    have hn0 : n = 0 := Int.abs_lt_one_iff.1 (by
      exact_mod_cast (by nlinarith : |(n : ℝ)| < 1))
    rw [hn0, Int.cast_zero, abs_zero, zero_mul] at hη_le
    exact hη.not_ge hη_le
  obtain ⟨V, hV⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    h.continuous_velocity.continuousOn
  have hV0 : 0 ≤ V := (norm_nonneg _).trans (hV 0 ⟨le_rfl, hT.le⟩)
  refine ⟨d / (V + 1), by positivity, fun t s ε hε hεlt he => ?_⟩
  -- shift `t` into `[0, T]`, then `s` to within half a period of it
  wlog ht : t ∈ Icc 0 T generalizing t
  · have hmem := toIcoMod_mem_Ico hT 0 t
    rw [zero_add] at hmem
    refine this (toIcoMod hT 0 t) ?_ (Ico_subset_Icc_self hmem)
    rw [toIcoMod, h.periodic.sub_zsmul_eq, h.periodic_velocity.sub_zsmul_eq, he]
  wlog hs : s ∈ Ico (t - T / 2) (t - T / 2 + T) generalizing s
  · refine this (toIcoMod hT (t - T / 2) s) ?_ (toIcoMod_mem_Ico hT _ s)
    rw [he, toIcoMod, h.periodic.sub_zsmul_eq]
  have hst : |s - t| ≤ T / 2 := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hdiff : φ s - φ t = ε * Complex.I * v t := by rw [← he]; ring
  rcases le_or_gt η |s - t| with hηs | hηs
  · -- `s` far from `t`
    have hdV : d ≤ |ε| * V := calc
      d ≤ ‖φ s - φ t‖ :=
        hfar (t, s) ⟨⟨ht, by constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]⟩, hηs, hst⟩
      _ = |ε| * ‖v t‖ := by simp [hdiff]
      _ ≤ |ε| * V := by gcongr; exact hV t ht
    rw [lt_div_iff₀ (by positivity)] at hεlt
    linarith [abs_nonneg ε]
  · -- `s` near `t`: let `ρ r` be the component of `φ r - φ t` along `v t`
    set ρ : ℝ → ℝ := fun r => ((φ r - φ t) * conj (v t)).re with hρ
    have hder r : HasDerivAt ρ (v r * conj (v t)).re r :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (((h.hasDerivAt r).sub_const _).mul_const _)
    have hmono : StrictMonoOn ρ (Metric.ball t η) :=
      strictMonoOn_of_deriv_pos (convex_ball t η)
        (fun r _ => (hder r).continuousAt.continuousWithinAt) fun r hr => by
          rw [(hder r).deriv]
          exact hηO t ht r (interior_subset hr)
    have hρs : ρ s = ρ t := by
      simp only [hρ, hdiff]
      rw [mul_assoc, Complex.mul_conj]
      simp
    obtain rfl : s = t := hmono.injOn hηs (Metric.mem_ball_self hη) hρs
    rw [sub_self, eq_comm] at hdiff
    simp [hε, h.velocity_ne_zero s] at hdiff

/-- Every point off the curve lies on a normal segment, drawn from a nearest point of the curve,
that does not meet the curve again. -/
private lemma exists_normal_segment (h : IsSimpleClosedCurve φ v T) {q : ℂ} (hq : q ∉ range φ) :
    ∃ t ε : ℝ, ε ≠ 0 ∧ q = φ t + ε * Complex.I * v t ∧
      ∀ r ∈ Ioc (0 : ℝ) 1, φ t + (r * ε : ℝ) * Complex.I * v t ∉ range φ := by
  /- Let `φ t` be a point of the curve nearest to `q`. The derivative of `‖φ s - q‖ ^ 2` vanishes at
  `s = t`, so `q - φ t` is normal to `v t`, that is, `q = φ t + ε i v t`. A point `φ s` on the
  segment from `φ t` to `q`, other than `φ t`, would be nearer to `q` than `φ t`. -/
  obtain ⟨t, hmin⟩ : ∃ t, ∀ s, ‖φ t - q‖ ≤ ‖φ s - q‖ := by
    obtain ⟨t, -, hmin⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_isMinOn
      (nonempty_Icc.2 h.period_pos.le) (f := fun t => ‖φ t - q‖)
      (h.continuous.sub continuous_const).norm.continuousOn
    refine ⟨t, fun s => ?_⟩
    obtain ⟨s', hs', hs''⟩ : φ s ∈ φ '' Icc 0 T := h.image_Icc ▸ mem_range_self s
    rw [← hs'']; exact hmin hs'
  have hv0 := h.velocity_ne_zero t
  have horth : ((q - φ t) / v t).re = 0 := by
    have hlocal : IsLocalMin (fun s => ‖φ s - q‖ ^ 2) t :=
      .of_forall fun s => pow_le_pow_left₀ (norm_nonneg _) (hmin s) 2
    have hinner := hlocal.hasDerivAt_eq_zero ((h.hasDerivAt t).sub_const q).norm_sq
    rw [Complex.inner] at hinner
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re,
      Complex.sub_im] at hinner
    rw [Complex.div_re, ← add_div, Complex.sub_re, Complex.sub_im]
    exact div_eq_zero_iff.2 (.inl (by linarith))
  set ε : ℝ := ((q - φ t) / v t).im with hε
  have hrepr : q = φ t + ε * Complex.I * v t := by
    have hquot : (q - φ t) / v t = ε * Complex.I := Complex.ext (by simp [horth]) (by simp [hε])
    rw [← hquot, div_mul_cancel₀ _ hv0, add_sub_cancel]
  have hε0 : ε ≠ 0 := by
    intro h0
    rw [h0] at hrepr
    exact hq ⟨t, by simpa using hrepr.symm⟩
  refine ⟨t, ε, hε0, hrepr, ?_⟩
  rintro r hr ⟨s, hs⟩
  have hpos : 0 < |ε| * ‖v t‖ := by positivity
  have hcloser : ‖φ s - q‖ < ‖φ t - q‖ := calc
    ‖φ s - q‖ = ‖(((r - 1) * ε : ℝ) : ℂ) * Complex.I * v t‖ := by
      rw [hs, hrepr]; congr 1; push_cast; ring
    _ = (1 - r) * (|ε| * ‖v t‖) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, Real.norm_eq_abs, abs_mul,
        abs_of_nonpos (by linarith [hr.2])]
      ring
    _ < |ε| * ‖v t‖ := by nlinarith [hr.1]
    _ = ‖φ t - q‖ := by rw [norm_sub_rev, hrepr, add_sub_cancel_left]; simp
  exact (hmin s).not_gt hcloser

/-- The sign of the imaginary part of `(φ - p) / (φ - q)` as the curve passes between two points `p`
and `q` placed symmetrically on its normal. -/
private lemma eventually_sign_im {φ : ℝ → ℂ} {t₀ ε : ℝ} {P V : ℂ} (hd : HasDerivAt φ V t₀)
    (hP : φ t₀ = P) (hV : V ≠ 0) (hε : 0 < ε) :
    Tendsto (fun t => (φ t - (P + ε * Complex.I * V)) / (φ t - (P - ε * Complex.I * V))) (𝓝 t₀)
        (𝓝 (-1)) ∧
      ∀ᶠ t in 𝓝 t₀, SignType.sign
        ((φ t - (P + ε * Complex.I * V)) / (φ t - (P - ε * Complex.I * V))).im =
          SignType.sign (t₀ - t) := by
  -- at `t₀` the quotient is `-1` and its derivative is `-2 i / ε`, so its imaginary part decreases
  -- through zero there
  have hε' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  have hne : φ t₀ - (P - ε * Complex.I * V) ≠ 0 := by
    rw [hP, sub_sub_cancel]
    exact mul_ne_zero (mul_ne_zero hε' Complex.I_ne_zero) hV
  have hval : (φ t₀ - (P + ε * Complex.I * V)) / (φ t₀ - (P - ε * Complex.I * V)) = -1 := by
    rw [div_eq_iff hne, hP]; ring
  have hquot : HasDerivAt
      (fun t => (φ t - (P + ε * Complex.I * V)) / (φ t - (P - ε * Complex.I * V)))
      ((-2 / ε : ℝ) * Complex.I) t₀ := by
    refine ((hd.sub_const _).div (hd.sub_const _) hne).congr_deriv ?_
    rw [div_eq_iff (pow_ne_zero 2 hne), hP]
    push_cast
    field_simp
    ring_nf
    simp only [show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring]
    ring
  refine ⟨hval ▸ hquot.continuousAt.tendsto, ?_⟩
  have him : HasDerivAt (fun t =>
      -((φ t - (P + ε * Complex.I * V)) / (φ t - (P - ε * Complex.I * V))).im) (2 / ε) t₀ := by
    refine (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t₀ hquot).neg.congr_deriv ?_
    rw [Complex.imCLM_apply, Complex.im_ofReal_mul, Complex.I_im]
    ring
  have := eventually_nhdsWithin_sign_eq_of_deriv_pos (by rw [him.deriv]; positivity)
    (by rw [hval]; simp)
  filter_upwards [this] with t ht
  rw [Left.sign_neg] at ht
  rw [← neg_sub t t₀, Left.sign_neg, ← ht, neg_neg]

/-- Crossing the curve from right to left raises the winding integral by `2 π i`. -/
private lemma windingIntegral_sub (h : IsSimpleClosedCurve φ v T) {ε₀ : ℝ}
    (hε₀ : ∀ t s ε : ℝ, ε ≠ 0 → |ε| < ε₀ → φ t + ε * Complex.I * v t ≠ φ s) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε < ε₀) :
    windingIntegral φ v 0 T (φ 0 + ε * Complex.I * v 0) -
      windingIntegral φ v 0 T (φ 0 - ε * Complex.I * v 0) = 2 * Real.pi * Complex.I := by
  /- Let `p` and `q` be the two points, left and right of `φ 0`. For `0 < t < T` the curve misses
  the segment from `p` to `q`, so `(φ - p) / (φ - q)` misses the nonpositive reals and its
  principal logarithm is an antiderivative of `v / (φ - p) - v / (φ - q)`. At both ends of the
  period the quotient tends to `-1`: from below as `t ↓ 0`, where the logarithm tends to `-π i`,
  and from above as `t ↑ T`, where it tends to `π i`. -/
  have hT := h.period_pos
  set p := φ 0 + ε * Complex.I * v 0 with hp
  set q := φ 0 - ε * Complex.I * v 0 with hq
  have hpφ t : φ t - p ≠ 0 := sub_ne_zero.2 (hε₀ 0 t ε hε.ne' (by rwa [abs_of_pos hε])).symm
  have hqφ t : φ t - q ≠ 0 := by
    refine sub_ne_zero.2 fun h' => hε₀ 0 t (-ε) (neg_ne_zero.2 hε.ne')
      (by rwa [abs_neg, abs_of_pos hε]) ?_
    rw [h', hq]; push_cast; ring
  -- inside a period the curve avoids the normal segment at `φ 0`
  have hseg t (ht : t ∈ Ioo 0 T) : φ t ∉ segment ℝ p q := by
    rw [segment_eq_image_lineMap]
    rintro ⟨r, hr, hr'⟩
    rw [AffineMap.lineMap_apply_module] at hr'
    have hφt : φ t = φ 0 + ((1 - 2 * r) * ε : ℝ) * Complex.I * v 0 := by
      rw [← hr', hp, hq]; simp only [Complex.real_smul]; push_cast; ring
    rcases eq_or_ne ((1 - 2 * r) * ε) 0 with h0 | h0
    · -- the midpoint is `φ 0` itself, which the curve does not meet again before time `T`
      rw [h0, Complex.ofReal_zero, zero_mul, zero_mul, add_zero] at hφt
      exact ht.1.ne' (h.injOn ⟨ht.1.le, ht.2⟩ ⟨le_rfl, hT⟩ hφt)
    · refine hε₀ 0 t _ h0 ?_ hφt.symm
      have : |1 - 2 * r| ≤ 1 := abs_le.2 ⟨by linarith [hr.2], by linarith [hr.1]⟩
      rw [abs_mul, abs_of_pos hε]
      nlinarith
  -- the limits of the logarithm at the two ends of the period
  obtain ⟨hlim0, hsign0⟩ := eventually_sign_im (h.hasDerivAt 0) rfl (h.velocity_ne_zero 0) hε
  obtain ⟨hlimT, hsignT⟩ := eventually_sign_im (h.hasDerivAt T) h.apply_zero.symm
    (h.velocity_ne_zero T) hε
  rw [show v T = v 0 by simpa using h.periodic_velocity 0] at hlimT hsignT
  have hstart : Tendsto (fun t => Complex.log ((φ t - p) / (φ t - q))) (𝓝[>] 0)
      (𝓝 (-(Real.pi * Complex.I))) := by
    have := Complex.tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero (z := -1) (by simp) (by simp)
    rw [norm_neg, norm_one, Real.log_one, Complex.ofReal_zero, zero_sub] at this
    refine this.comp (tendsto_nhdsWithin_iff.2 ⟨hlim0.mono_left nhdsWithin_le_nhds, ?_⟩)
    filter_upwards [nhdsWithin_le_nhds hsign0, self_mem_nhdsWithin] with t hsign (ht : 0 < t)
    rwa [zero_sub, sign_neg (neg_lt_zero.2 ht), sign_eq_neg_one_iff] at hsign
  have hend : Tendsto (fun t => Complex.log ((φ t - p) / (φ t - q))) (𝓝[<] T)
      (𝓝 (Real.pi * Complex.I)) := by
    have := (Complex.continuousWithinAt_log_of_re_neg_of_im_zero (z := -1) (by simp)
      (by simp)).tendsto
    rw [Complex.log_neg_one] at this
    refine this.comp (tendsto_nhdsWithin_iff.2 ⟨hlimT.mono_left nhdsWithin_le_nhds, ?_⟩)
    filter_upwards [nhdsWithin_le_nhds hsignT, self_mem_nhdsWithin] with t hsign (ht : t < T)
    rw [sign_pos (sub_pos.2 ht), sign_eq_one_iff] at hsign
    exact hsign.le
  have hint (c : ℂ) (hc : ∀ t, φ t - c ≠ 0) :
      IntervalIntegrable (fun t => v t / (φ t - c)) MeasureTheory.volume 0 T :=
    (h.continuous_velocity.div (h.continuous.sub continuous_const) hc).intervalIntegrable _ _
  have hlog t (ht : t ∈ Ioo 0 T) : HasDerivAt (fun t => Complex.log ((φ t - p) / (φ t - q)))
      (v t / (φ t - p) - v t / (φ t - q)) t := by
    refine ((((h.hasDerivAt t).sub_const p).div ((h.hasDerivAt t).sub_const q) (hqφ t)).clog_real
      (div_sub_mem_slitPlane (hseg t ht))).congr_deriv ?_
    have := hpφ t
    have := hqφ t
    simp only [Pi.div_apply]
    field_simp
  calc windingIntegral φ v 0 T p - windingIntegral φ v 0 T q
      = ∫ t in 0..T, (v t / (φ t - p) - v t / (φ t - q)) :=
        (intervalIntegral.integral_sub (hint p hpφ) (hint q hqφ)).symm
    _ = Real.pi * Complex.I - -(Real.pi * Complex.I) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hT hlog
          ((hint p hpφ).sub (hint q hqφ)) hstart hend
    _ = 2 * Real.pi * Complex.I := by ring

/-- **The two sides of a simple closed curve.** There is a direction `σ = 1` (counterclockwise) or
`σ = -1` such that the curve winds `σ` times around every point that it encloses and not at all
around the other points. The points just left of `φ 0` are enclosed exactly when `σ = 1`. -/
private theorem exists_windingIntegral_eq (h : IsSimpleClosedCurve φ v T) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      (∀ q ∉ range φ, Bornology.IsBounded (connectedComponentIn (range φ)ᶜ q) →
        windingIntegral φ v 0 T q = σ * (2 * Real.pi * Complex.I)) ∧
      (∀ q ∉ range φ, ¬ Bornology.IsBounded (connectedComponentIn (range φ)ᶜ q) →
        windingIntegral φ v 0 T q = 0) ∧
      ∀ᶠ ε : ℝ in 𝓝[>] 0, windingIntegral φ v 0 T (φ 0 + ε * Complex.I * v 0) =
        (1 + σ) * (Real.pi * Complex.I) := by
  /- For `τ = ± 1` let `side τ` be the strip of points `φ t + τ r i v t`, `0 < r < ε₀`, along the
  left (`τ = 1`) or right (`τ = -1`) side of the curve. The strips are connected and miss the curve,
  and the component of any point off the curve contains one of them: walk along a normal segment to
  the curve. The winding integral `W` is constant on components, so off the curve it takes only the
  values it has on the two strips, and these differ by `2 π i`. Far away `W = 0`. Hence `W = 0` on
  one strip, the outer one `τ₀`, and `W = -τ₀ 2 π i` on the other; take `σ = -τ₀`.
  It remains to compare with boundedness. A component that contains the outer strip contains all
  far points, so it is unbounded. A component where `W ≠ 0` has no far points, so it is bounded. -/
  obtain ⟨ε₀, hε₀, hne⟩ := h.exists_forall_ne
  have hφ := h.continuous
  have hv := h.continuous_velocity
  set W : ℂ → ℂ := windingIntegral φ v 0 T
  have hconst {q z : ℂ} (hq : q ∉ range φ) (hz : z ∈ connectedComponentIn (range φ)ᶜ q) :
      W q = W z :=
    h.isC1Curve.windingIntegral_eq_of_isPreconnected h.apply_zero
      isPreconnected_connectedComponentIn (h.image_Icc ▸
        disjoint_left.2 fun _ hx => connectedComponentIn_subset _ _ hx)
      (mem_connectedComponentIn hq) hz
  -- Step 1: the two strips
  set side : ℝ → Set ℂ := fun τ =>
    (fun p : ℝ × ℝ => φ p.1 + (τ * p.2 : ℝ) * Complex.I * v p.1) '' (univ ×ˢ Ioo 0 ε₀)
  have hside_conn τ : IsPreconnected (side τ) :=
    (isPreconnected_univ.prod isPreconnected_Ioo).image _ (Continuous.continuousOn (by fun_prop))
  have hside_disj {τ : ℝ} (hτ : τ = 1 ∨ τ = -1) : Disjoint (side τ) (range φ) := by
    rw [disjoint_left]
    rintro _ ⟨⟨t, r⟩, ⟨-, hr⟩, rfl⟩ ⟨s, hs⟩
    refine hne t s (τ * r) ?_ ?_ hs.symm <;> rcases hτ with rfl | rfl <;>
      simp [abs_of_pos hr.1, hr.1.ne', hr.2]
  have hjoin q (hq : q ∉ range φ) :
      ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ side τ ⊆ connectedComponentIn (range φ)ᶜ q := by
    obtain ⟨t, ε, hε, rfl, hseg⟩ := h.exists_normal_segment hq
    obtain ⟨τ, hτ, hτε⟩ : ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ τ * |ε| = ε := by
      rcases lt_or_gt_of_ne hε with h' | h'
      · exact ⟨-1, .inr rfl, by rw [abs_of_neg h']; ring⟩
      · exact ⟨1, .inl rfl, by rw [abs_of_pos h']; ring⟩
    -- the normal segment `N` starts inside the strip, so `side τ ∪ N` is connected
    set N := (fun r : ℝ => φ t + (r * ε : ℝ) * Complex.I * v t) '' Ioc 0 1
    obtain ⟨r, hr, hrε⟩ : ∃ r ∈ Ioc (0 : ℝ) 1, r * |ε| < ε₀ := by
      refine ⟨min 1 (ε₀ / (2 * |ε|)), ⟨by positivity, min_le_left _ _⟩, ?_⟩
      calc min 1 (ε₀ / (2 * |ε|)) * |ε| ≤ ε₀ / (2 * |ε|) * |ε| := by
            gcongr; exact min_le_right _ _
        _ = ε₀ / 2 := by field_simp
        _ < ε₀ := half_lt_self hε₀
    have hmeet : φ t + (r * ε : ℝ) * Complex.I * v t ∈ side τ := by
      refine ⟨(t, r * |ε|), ⟨mem_univ _, mul_pos hr.1 (abs_pos.2 hε), hrε⟩, ?_⟩
      simp only [mul_left_comm τ r, hτε]
    have hconn : IsPreconnected (side τ ∪ N) := (hside_conn τ).union _ hmeet ⟨r, hr, rfl⟩
      (isPreconnected_Ioc.image _ (Continuous.continuousOn (by fun_prop)))
    have hdisj : Disjoint (side τ ∪ N) (range φ) := by
      refine disjoint_union_left.2 ⟨hside_disj hτ, disjoint_left.2 ?_⟩
      rintro _ ⟨r, hr, rfl⟩
      exact hseg r hr
    exact ⟨τ, hτ, subset_union_left.trans (hconn.subset_connectedComponentIn
      (.inr ⟨1, by simp, by simp⟩) hdisj.subset_compl_right)⟩
  -- Step 2: the values of `W` on the strips, read off at the base points `b τ`
  set b : ℝ → ℂ := fun τ => φ 0 + (τ * (ε₀ / 2) : ℝ) * Complex.I * v 0 with hb_def
  have hb τ : b τ ∈ side τ := ⟨(0, ε₀ / 2), ⟨mem_univ _, half_pos hε₀, half_lt_self hε₀⟩, rfl⟩
  have hval {q : ℂ} {τ : ℝ} (hq : q ∉ range φ)
      (hsub : side τ ⊆ connectedComponentIn (range φ)ᶜ q) : W q = W (b τ) :=
    hconst hq (hsub (hb τ))
  have hjump : W (b 1) - W (b (-1)) = 2 * Real.pi * Complex.I := by
    have hright : b (-1) = φ 0 - ((ε₀ / 2 : ℝ) : ℂ) * Complex.I * v 0 := by
      simp only [hb_def]; push_cast; ring
    rw [hright, hb_def]
    simp only [one_mul]
    exact h.windingIntegral_sub hne (half_pos hε₀) (half_lt_self hε₀)
  -- Step 3: far away `W = 0`, which singles out the outer side `τ₀`
  obtain ⟨R, hR⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hφ.continuousOn
  have hfar_notMem z (hz : R < ‖z‖) : z ∉ range φ := by
    rw [← h.image_Icc]
    rintro ⟨t, ht, rfl⟩
    exact (hR t ht).not_gt hz
  have hfar z (hz : R < ‖z‖) : W z = 0 :=
    h.isC1Curve.windingIntegral_eq_zero h.apply_zero (c := 0) (by simpa using hR)
      (by simpa using hz)
  obtain ⟨τ₀, hτ₀, houter⟩ : ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ W (b τ) = 0 := by
    obtain ⟨z, hz⟩ := NormedSpace.exists_lt_norm ℂ ℂ R
    obtain ⟨τ, hτ, hsub⟩ := hjoin z (hfar_notMem z hz)
    exact ⟨τ, hτ, by rw [← hval (hfar_notMem z hz) hsub, hfar z hz]⟩
  have hinner : W (b (-τ₀)) = (-τ₀ : ℝ) * (2 * Real.pi * Complex.I) := by
    rcases hτ₀ with rfl | rfl
    · rw [houter] at hjump; push_cast; linear_combination -hjump
    · rw [houter] at hjump; rw [neg_neg]; push_cast; linear_combination hjump
  have hinner_ne : W (b (-τ₀)) ≠ 0 := by
    rw [hinner]
    refine mul_ne_zero ?_ Complex.two_pi_I_ne_zero
    rcases hτ₀ with rfl | rfl <;> simp
  have hsides {τ : ℝ} (hτ : τ = 1 ∨ τ = -1) : τ = τ₀ ∨ τ = -τ₀ := by
    rcases hτ with rfl | rfl <;> rcases hτ₀ with rfl | rfl <;> simp
  have hfar_outer z (hz : R < ‖z‖) : side τ₀ ⊆ connectedComponentIn (range φ)ᶜ z := by
    obtain ⟨τ, hτ, hsub⟩ := hjoin z (hfar_notMem z hz)
    rcases hsides hτ with hτ' | hτ'
    · exact hτ' ▸ hsub
    · rw [hτ'] at hsub
      exact absurd (hfar z hz) (hval (hfar_notMem z hz) hsub ▸ hinner_ne)
  -- Step 4: the three claims, with `σ = -τ₀`
  refine ⟨-τ₀, by rcases hτ₀ with rfl | rfl <;> simp, fun q hq hbdd => ?_,
    fun q hq hunbdd => ?_, ?_⟩
  · obtain ⟨τ, hτ, hsub⟩ := hjoin q hq
    rcases hsides hτ with hτ' | hτ'
    · -- the component of `q` contains the outer strip, hence points of arbitrarily large norm
      exfalso
      rw [hτ'] at hsub
      obtain ⟨R', hR'⟩ := hbdd.exists_norm_le
      obtain ⟨z, hz⟩ := NormedSpace.exists_lt_norm ℂ ℂ (max R R')
      obtain ⟨hzR, hzR'⟩ := max_lt_iff.1 hz
      have hzq : z ∈ connectedComponentIn (range φ)ᶜ q := by
        rw [connectedComponentIn_eq (hsub (hb τ₀)),
          ← connectedComponentIn_eq (hfar_outer z hzR (hb τ₀))]
        exact mem_connectedComponentIn (hfar_notMem z hzR)
      exact (hR' z hzq).not_gt hzR'
    · rw [hτ'] at hsub
      rw [hval hq hsub, hinner]
  · -- if `W q ≠ 0`, the component of `q` stays in the disc of radius `R`
    by_contra hWq
    refine hunbdd ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := R)).subset fun z hz => ?_)
    rw [mem_closedBall_zero_iff]
    by_contra! hzR
    exact hWq ((hconst hq hz).trans (hfar z hzR))
  · -- the points just left of `φ 0` lie in the left strip
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
    have hmem : φ 0 + ε * Complex.I * v 0 ∈ side 1 := ⟨(0, ε), ⟨mem_univ _, hε⟩, by simp⟩
    have hleft := hside_disj (.inl rfl)
    rw [hval (disjoint_left.1 hleft hmem)
      ((hside_conn 1).subset_connectedComponentIn hmem hleft.subset_compl_right)]
    rcases hτ₀ with rfl | rfl
    · rw [houter]; push_cast; ring
    · rw [neg_neg] at hinner ⊢
      rw [hinner]; push_cast; ring

end IsSimpleClosedCurve
