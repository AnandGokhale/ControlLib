/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Architect

/-!
# The winding integral of a plane curve
-/

@[expose] public section

open Filter Set Topology

/-- `γ` is a `C¹` curve on `[a, b]` with velocity `γ'`. -/
@[blueprint "def:isC1Curve"
  (title := "Continuously differentiable plane curve")
  (statement := /-- Let $a \le b$. A map $\gamma : [a, b] \to \mathbb{C}$ is a \emph{$C^1$ curve
    with velocity} $\gamma'$ when $\gamma$ and $\gamma'$ are continuous on $[a, b]$ and
    $\dot\gamma(t) = \gamma'(t)$ for $a < t < b$. -/)]
structure IsC1Curve
    (γ γ' : ℝ → ℂ)
    (a b : ℝ) : Prop where
  /-- The interval is not reversed. -/
  le : a ≤ b
  /-- The curve is continuous, end points included. -/
  continuousOn : ContinuousOn γ (Icc a b)
  /-- `γ'` is the velocity. -/
  hasDerivAt : ∀ t ∈ Ioo a b, HasDerivAt γ (γ' t) t
  /-- The velocity is continuous, end points included. -/
  continuousOn_deriv : ContinuousOn γ' (Icc a b)

namespace IsC1Curve

variable {γ γ' κ κ' : ℝ → ℂ} {a b : ℝ}

private lemma sub_const (h : IsC1Curve γ γ' a b) (q : ℂ) : IsC1Curve (fun t => γ t - q) γ' a b :=
  ⟨h.le, h.continuousOn.sub continuousOn_const, fun t ht => (h.hasDerivAt t ht).sub_const q,
    h.continuousOn_deriv⟩

private lemma intervalIntegrable_div (h : IsC1Curve γ γ' a b) (h0 : ∀ t ∈ Icc a b, γ t ≠ 0) :
    IntervalIntegrable (fun t => γ' t / γ t) MeasureTheory.volume a b :=
  ContinuousOn.intervalIntegrable (by
    rw [uIcc_of_le h.le]; exact h.continuousOn_deriv.div h.continuousOn h0)

/-- The logarithmic integral of a curve is the increment of any continuous logarithm. -/
private lemma integral_div_eq_sub (h : IsC1Curve γ γ' a b) {l : ℝ → ℂ}
    (hl : ContinuousOn l (Icc a b))
    (hexp : ∀ t ∈ Icc a b, Complex.exp (l t) = γ t) :
    ∫ t in a..b, γ' t / γ t = l b - l a := by
  have h0 t (ht : t ∈ Icc a b) : γ t ≠ 0 := hexp t ht ▸ Complex.exp_ne_zero _
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h.le hl (fun t ht => ?_)
    (h.intervalIntegrable_div h0)
  have htI := Ioo_subset_Icc_self ht
  -- near `t` the logarithm is `l t + log (γ s / γ t)`
  have hloc : l =ᶠ[𝓝 t] fun s => l t + Complex.log (γ s / γ t) := by
    have him : ContinuousAt (fun s => (l s - l t).im) t :=
      Complex.continuous_im.continuousAt.comp
        ((hl.continuousAt (Icc_mem_nhds ht.1 ht.2)).sub continuousAt_const)
    filter_upwards [Ioo_mem_nhds ht.1 ht.2,
      him.eventually (Ioo_mem_nhds (a := -Real.pi) (b := Real.pi) (by simp [Real.pi_pos])
        (by simp [Real.pi_pos]))] with s hs hs'
    rw [← hexp s (Ioo_subset_Icc_self hs), ← hexp t htI, ← Complex.exp_sub,
      Complex.log_exp hs'.1 hs'.2.le, add_sub_cancel]
  have hd : HasDerivAt (fun s => l t + Complex.log (γ s / γ t)) (γ' t / γ t) t := by
    have h1 : γ t / γ t = 1 := div_self (h0 t htI)
    have := ((h.hasDerivAt t ht).div_const (γ t)).clog_real
      (by rw [h1]; exact Complex.one_mem_slitPlane)
    rw [h1, div_one] at this
    exact this.const_add _
  exact hd.congr_of_eventuallyEq hloc

/-- Two curves whose quotient avoids the nonpositive reals. -/
private lemma integral_div_sub_integral_div (h : IsC1Curve γ γ' a b) (h' : IsC1Curve κ κ' a b)
    (h0 : ∀ t ∈ Icc a b, γ t ≠ 0) (h0' : ∀ t ∈ Icc a b, κ t ≠ 0)
    (hs : ∀ t ∈ Icc a b, γ t / κ t ∈ Complex.slitPlane) :
    (∫ t in a..b, γ' t / γ t) - ∫ t in a..b, κ' t / κ t =
      Complex.log (γ b / κ b) - Complex.log (γ a / κ a) := by
  -- the left side is the logarithmic integral of the quotient `γ / κ`, and along this curve the
  -- principal logarithm is continuous
  have hquot : IsC1Curve (fun t => γ t / κ t)
      (fun t => (γ' t * κ t - γ t * κ' t) / κ t ^ 2) a b :=
    ⟨h.le, h.continuousOn.div h'.continuousOn h0',
      fun t ht => (h.hasDerivAt t ht).div (h'.hasDerivAt t ht) (h0' t (Ioo_subset_Icc_self ht)),
      ((h.continuousOn_deriv.mul h'.continuousOn).sub
        (h.continuousOn.mul h'.continuousOn_deriv)).div (h'.continuousOn.pow 2)
        fun t ht => pow_ne_zero 2 (h0' t ht)⟩
  calc (∫ t in a..b, γ' t / γ t) - ∫ t in a..b, κ' t / κ t
      = ∫ t in a..b, (γ' t / γ t - κ' t / κ t) :=
        (intervalIntegral.integral_sub (h.intervalIntegrable_div h0)
          (h'.intervalIntegrable_div h0')).symm
    _ = ∫ t in a..b, (γ' t * κ t - γ t * κ' t) / κ t ^ 2 / (γ t / κ t) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_le h.le] at ht
        have := h0 t ht
        have := h0' t ht
        field_simp
    _ = Complex.log (γ b / κ b) - Complex.log (γ a / κ a) :=
        hquot.integral_div_eq_sub (hquot.continuousOn.clog hs)
          fun t ht => Complex.exp_log (div_ne_zero (h0 t ht) (h0' t ht))

/-- Closed curves whose quotient avoids the nonpositive reals have the same logarithmic
integral. -/
private lemma integral_div_eq_of_slitPlane (h : IsC1Curve γ γ' a b) (h' : IsC1Curve κ κ' a b)
    (hc : γ a = γ b) (hc' : κ a = κ b)
    (h0 : ∀ t ∈ Icc a b, γ t ≠ 0) (h0' : ∀ t ∈ Icc a b, κ t ≠ 0)
    (hs : ∀ t ∈ Icc a b, γ t / κ t ∈ Complex.slitPlane) :
    ∫ t in a..b, γ' t / γ t = ∫ t in a..b, κ' t / κ t := by
  rw [← sub_eq_zero, h.integral_div_sub_integral_div h' h0 h0' hs, hc, hc', sub_self]

/-- Closed curves that stay closer to each other than to `0` have the same logarithmic
integral. -/
private lemma integral_div_eq_of_norm_sub_lt (h : IsC1Curve γ γ' a b) (h' : IsC1Curve κ κ' a b)
    (hc : γ a = γ b) (hc' : κ a = κ b) (hlt : ∀ t ∈ Icc a b, ‖γ t - κ t‖ < ‖κ t‖) :
    ∫ t in a..b, γ' t / γ t = ∫ t in a..b, κ' t / κ t := by
  have h0' t (ht : t ∈ Icc a b) : κ t ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt (hlt t ht))
  refine h.integral_div_eq_of_slitPlane h' hc hc' (fun t ht h0 => ?_) h0' fun t ht => ?_
  · have := hlt t ht
    rw [h0, zero_sub, norm_neg] at this
    exact this.false
  · -- the quotient stays in the disc of radius `1` around `1`
    refine Complex.ball_one_subset_slitPlane ?_
    rw [mem_ball_iff_norm, div_sub_one (h0' t ht), norm_div, div_lt_one (norm_pos_iff.2 (h0' t ht))]
    exact hlt t ht

end IsC1Curve

/-- The quotient `(z - p) / (z - q)` is a nonpositive real only when `z` lies between `p` and
`q`. -/
private lemma div_sub_mem_slitPlane {p q z : ℂ} (hz : z ∉ segment ℝ p q) :
    (z - p) / (z - q) ∈ Complex.slitPlane := by
  -- if the quotient is a real number `c ≤ 0`, then `z = (p - c q) / (1 - c)`, a point between `p`
  -- and `q`
  have hq : z - q ≠ 0 := fun h => hz (sub_eq_zero.1 h ▸ right_mem_segment ℝ p q)
  rw [Complex.mem_slitPlane_iff_not_le_zero]
  intro hle
  obtain ⟨hre, him⟩ := Complex.le_def.1 hle
  set c := (z - p) / (z - q) with hc
  have hreal : c = (c.re : ℂ) := Complex.ext rfl (by simpa using him)
  have hre' : c.re ≤ 0 := by simpa using hre
  have hzp : z - p = c.re * (z - q) := by rw [← hreal, hc, div_mul_cancel₀ _ hq]
  have hpos : 0 < 1 - c.re := by linarith
  refine hz ⟨1 / (1 - c.re), -c.re / (1 - c.re), by positivity,
    div_nonneg (by linarith) hpos.le, by field_simp; ring, ?_⟩
  have hne : (1 - (c.re : ℂ)) ≠ 0 := by exact_mod_cast hpos.ne'
  simp only [Complex.real_smul]
  push_cast
  field_simp
  linear_combination -hzp

/-- The **winding integral** `∫ γ' / (γ - q)`: for a closed curve, `2 π i` times the number of turns
around `q`. -/
@[blueprint "def:windingIntegral"
  (title := "Winding integral")
  (statement := /-- The \emph{winding integral} of a curve $\gamma : [a, b] \to \mathbb{C}$ with
    velocity $\gamma'$ around $q \in \mathbb{C}$ is
    \[
      W(\gamma, q) = \int_a^b \frac{\gamma'(t)}{\gamma(t) - q}\, dt .
    \]
    For a closed curve that misses $q$ it is $2 \pi i$ times the winding number
    (\cref{def:windingNumber}) of $\gamma$ around $q$. -/)]
noncomputable def windingIntegral
    (γ γ' : ℝ → ℂ)
    (a b : ℝ)
    (q : ℂ) : ℂ :=
  ∫ t in a..b, γ' t / (γ t - q)

namespace IsC1Curve

variable {γ γ' : ℝ → ℂ} {a b : ℝ}

private lemma sub_ne_zero {q : ℂ} (hq : q ∉ γ '' Icc a b) : ∀ t ∈ Icc a b, γ t - q ≠ 0 :=
  fun t ht h => hq ⟨t, ht, _root_.sub_eq_zero.1 h⟩

private lemma windingIntegral_eq_of_segment (h : IsC1Curve γ γ' a b) (hc : γ a = γ b) {p q : ℂ}
    (hpq : Disjoint (segment ℝ p q) (γ '' Icc a b)) :
    windingIntegral γ γ' a b p = windingIntegral γ γ' a b q :=
  (h.sub_const p).integral_div_eq_of_slitPlane (h.sub_const q) (by simp [hc]) (by simp [hc])
    (sub_ne_zero (disjoint_left.1 hpq (left_mem_segment ℝ p q)))
    (sub_ne_zero (disjoint_left.1 hpq (right_mem_segment ℝ p q)))
    fun t ht => div_sub_mem_slitPlane fun h => disjoint_left.1 hpq h ⟨t, ht, rfl⟩

private lemma isClosed_image (h : IsC1Curve γ γ' a b) : IsClosed (γ '' Icc a b) :=
  (isCompact_Icc.image_of_continuousOn h.continuousOn).isClosed

/-- Near a point off the curve the winding integral is constant. -/
private lemma windingIntegral_eq_of_ball (h : IsC1Curve γ γ' a b) (hc : γ a = γ b) {p q : ℂ}
    {ρ : ℝ} (hρ : Disjoint (Metric.ball p ρ) (γ '' Icc a b)) (hq : q ∈ Metric.ball p ρ) :
    windingIntegral γ γ' a b p = windingIntegral γ γ' a b q :=
  h.windingIntegral_eq_of_segment hc (hρ.mono_left ((convex_ball p ρ).segment_subset
    (Metric.mem_ball_self (Metric.pos_of_mem_ball hq)) hq))

/-- The winding integral is constant on connected sets off the curve. -/
private lemma windingIntegral_eq_of_isPreconnected (h : IsC1Curve γ γ' a b) (hc : γ a = γ b)
    {S : Set ℂ} (hS : IsPreconnected S) (hd : Disjoint S (γ '' Icc a b)) {p q : ℂ} (hp : p ∈ S)
    (hq : q ∈ S) :
    windingIntegral γ γ' a b p = windingIntegral γ γ' a b q := by
  -- a locally constant function on a connected set is constant
  refine hS.induction₂ (fun p q => windingIntegral γ γ' a b p = windingIntegral γ γ' a b q)
    (fun x hx => ?_) (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm) hp hq
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 h.isClosed_image.isOpen_compl x
    (disjoint_left.1 hd hx)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hρ)] with y hy
  exact h.windingIntegral_eq_of_ball hc (disjoint_left.2 hball) hy

/-- A closed curve does not wind around the points outside a disc that contains it. -/
private lemma windingIntegral_eq_zero (h : IsC1Curve γ γ' a b) (hc : γ a = γ b) {c q : ℂ} {R : ℝ}
    (hR : ∀ t ∈ Icc a b, ‖γ t - c‖ ≤ R) (hq : R < ‖q - c‖) :
    windingIntegral γ γ' a b q = 0 := by
  -- `γ - q` stays closer to the constant curve `c - q` than that curve is to `0`
  have hconst : IsC1Curve (fun _ => c - q) (fun _ => 0) a b :=
    ⟨h.le, continuousOn_const, fun t _ => hasDerivAt_const t _, continuousOn_const⟩
  have := (h.sub_const q).integral_div_eq_of_norm_sub_lt hconst (by simp [hc]) rfl fun t ht => by
    rw [sub_sub_sub_cancel_right, norm_sub_rev c q]
    exact (hR t ht).trans_lt hq
  simpa [windingIntegral] using this

end IsC1Curve
