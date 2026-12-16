/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Architect

/-!
# Crossings of a segment by a plane curve
-/

@[expose] public section

-- these lemmas only serve the files that `import all` this one
set_option linter.privateModule false

open Filter Set Topology

/-- The change of the logarithmic integral of a curve between two points `p` and `q`, when the
curve avoids the segment from `p` to `q`. -/
private lemma integral_div_sub_sub {γ γ' : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hγ : ∀ t ∈ Icc a b, HasDerivAt γ (γ' t) t) (hγ' : ContinuousOn γ' (Icc a b)) {p q : ℂ}
    (hpq : ∀ t ∈ Icc a b, γ t ∉ segment ℝ p q) :
    (∫ t in a..b, γ' t / (γ t - p)) - ∫ t in a..b, γ' t / (γ t - q) =
      Complex.log ((γ b - p) / (γ b - q)) - Complex.log ((γ a - p) / (γ a - q)) := by
  -- The integrand `γ' / (γ - p) - γ' / (γ - q)` is the derivative of `log ((γ - p) / (γ - q))`.
  -- The principal logarithm may be used along the whole curve: the quotient is a nonpositive real
  -- only when `γ t` lies on the segment from `p` to `q`.
  have hp t (ht : t ∈ Icc a b) : γ t - p ≠ 0 := fun h =>
    hpq t ht (sub_eq_zero.1 h ▸ left_mem_segment ℝ p q)
  have hq t (ht : t ∈ Icc a b) : γ t - q ≠ 0 := fun h =>
    hpq t ht (sub_eq_zero.1 h ▸ right_mem_segment ℝ p q)
  have hint (c : ℂ) (hc : ∀ t ∈ Icc a b, γ t - c ≠ 0) :
      IntervalIntegrable (fun t => γ' t / (γ t - c)) MeasureTheory.volume a b :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hab]
      exact hγ'.div (ContinuousOn.sub (fun t ht => (hγ t ht).continuousAt.continuousWithinAt)
        continuousOn_const) hc)
  -- the quotient is never a nonpositive real
  have hslit t (ht : t ∈ Icc a b) : (γ t - p) / (γ t - q) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff_not_le_zero]
    intro hle
    obtain ⟨c, hc, hquot⟩ : ∃ c : ℝ, c ≤ 0 ∧ (γ t - p) / (γ t - q) = c :=
      ⟨_, (Complex.nonpos_iff.1 hle).1, Complex.ext rfl (Complex.nonpos_iff.1 hle).2⟩
    have hopposite : γ t - p = (-c) • (q - γ t) := by
      rw [(div_eq_iff (hq t ht)).1 hquot, Complex.real_smul]
      push_cast
      ring
    exact hpq t ht (mem_segment_iff_sameRay.2
      (hopposite ▸ SameRay.sameRay_nonneg_smul_left _ (neg_nonneg.2 hc)))
  -- the fundamental theorem of calculus
  rw [← intervalIntegral.integral_sub (hint p hp) (hint q hq)]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => Complex.log ((γ t - p) / (γ t - q))) (fun t ht => ?_)
    ((hint p hp).sub (hint q hq))
  rw [uIcc_of_le hab] at ht
  convert (((hγ t ht).sub_const p).div ((hγ t ht).sub_const q) (hq t ht)).clog_real (hslit t ht)
    using 1
  have := hp t ht
  have := hq t ht
  simp only [Pi.div_apply]
  field_simp

/-- A complex number with zero imaginary part is its real part. -/
private lemma ofReal_re_of_im_eq_zero {z : ℂ} (hz : z.im = 0) : (z.re : ℂ) = z :=
  Complex.ext rfl hz.symm

/-- The logarithmic integral around the closed curve made of `γ` on `[a, b]` and of the real
segment from `γ b` back to `γ a`. -/
private noncomputable def loopIntegral (γ γ' : ℝ → ℂ) (a b : ℝ) (p : ℂ) : ℂ :=
  (∫ t in a..b, γ' t / (γ t - p)) - ∫ r in (γ a).re..(γ b).re, 1 / ((r : ℂ) - p)

/-- The points of that closed curve. -/
private def loop (γ : ℝ → ℂ) (a b : ℝ) : Set ℂ :=
  γ '' Icc a b ∪ (fun r : ℝ => (r : ℂ)) '' Icc (γ a).re (γ b).re

private lemma isClosed_loop {γ : ℝ → ℂ} (hγ : Continuous γ) (a b : ℝ) : IsClosed (loop γ a b) :=
  ((isCompact_Icc.image hγ).union (isCompact_Icc.image Complex.continuous_ofReal)).isClosed

private lemma loopIntegral_eq_of_segment {γ γ' : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hγ : ∀ t, HasDerivAt γ (γ' t) t) (hγ' : Continuous γ')
    (ha : (γ a).im = 0) (hb : (γ b).im = 0) (hle : (γ a).re ≤ (γ b).re) {p q : ℂ}
    (hpq : Disjoint (segment ℝ p q) (loop γ a b)) :
    loopIntegral γ γ' a b p = loopIntegral γ γ' a b q := by
  -- From `p` to `q`, the integrals along the curve and along the real segment change by the same
  -- amount, because the two paths have the same end points.
  have hcurve := integral_div_sub_sub hab (fun t _ => hγ t) hγ'.continuousOn (p := p) (q := q)
    fun t ht h => disjoint_left.1 hpq h (Or.inl ⟨t, ht, rfl⟩)
  have hsegment := integral_div_sub_sub hle (γ := fun r : ℝ => (r : ℂ)) (γ' := fun _ => 1)
    (fun t _ => Complex.ofRealCLM.hasDerivAt) continuousOn_const (p := p) (q := q)
    fun t ht h => disjoint_left.1 hpq h (Or.inr ⟨t, ht, rfl⟩)
  rw [ofReal_re_of_im_eq_zero ha, ofReal_re_of_im_eq_zero hb] at hsegment
  unfold loopIntegral
  linear_combination hcurve - hsegment

/-- The logarithmic integral is constant on every connected set that avoids the curve. -/
private lemma loopIntegral_eq_of_isPreconnected {γ γ' : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hγ : ∀ t, HasDerivAt γ (γ' t) t) (hγ' : Continuous γ')
    (ha : (γ a).im = 0) (hb : (γ b).im = 0) (hle : (γ a).re ≤ (γ b).re) {S : Set ℂ}
    (hS : IsPreconnected S) (hSd : Disjoint S (loop γ a b)) {p q : ℂ} (hp : p ∈ S) (hq : q ∈ S) :
    loopIntegral γ γ' a b p = loopIntegral γ γ' a b q := by
  -- it is enough that the integral is constant on a small ball around each point of `S`
  refine hS.induction₂ (fun p q => loopIntegral γ γ' a b p = loopIntegral γ γ' a b q)
    (fun x hx => ?_) (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm) hp hq
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1
    (isClosed_loop (continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt) a b).isOpen_compl x
    (disjoint_left.1 hSd hx)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hρ)] with y hy
  exact loopIntegral_eq_of_segment hab hγ hγ' ha hb hle (disjoint_left.2 fun z hz =>
    hball ((convex_ball x ρ).segment_subset (Metric.mem_ball_self hρ) hy hz))

/-- The logarithmic integrals of a real segment `[c, d]` around the points `m + ε i` and `m - ε i`
differ by `2 i` times the angle under which `m + ε i` sees the segment. -/
private lemma integral_segment_sub_integral_segment (c d m : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (∫ r in c..d, 1 / ((r : ℂ) - (m + ε * Complex.I))) -
        (∫ r in c..d, 1 / ((r : ℂ) - (m - ε * Complex.I))) =
      2 * Complex.I *
        ((Real.arctan ((d - m) / ε) - Real.arctan ((c - m) / ε) : ℝ) : ℂ) := by
  -- the difference of the integrands is the derivative of `2 i arctan ((r - m) / ε)`
  have hε' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  have hne1 (r : ℝ) : (r : ℂ) - (m + ε * Complex.I) ≠ 0 := fun h =>
    hε.ne' (by simpa using congrArg Complex.im h)
  have hne2 (r : ℝ) : (r : ℂ) - (m - ε * Complex.I) ≠ 0 := fun h =>
    hε.ne' (by simpa using congrArg Complex.im h)
  have hderiv (r : ℝ) : HasDerivAt
      (fun r : ℝ => 2 * Complex.I * ((Real.arctan ((r - m) / ε) : ℝ) : ℂ))
      (1 / ((r : ℂ) - (m + ε * Complex.I)) - 1 / ((r : ℂ) - (m - ε * Complex.I))) r := by
    convert ((((hasDerivAt_id' r).sub_const m).div_const ε).arctan.ofReal_comp).const_mul
      (2 * Complex.I) using 1
    have hpos : ((1 : ℂ) + ((r - m) / ε) ^ 2) ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < 1 + ((r - m) / ε) ^ 2).ne'
    have hprod : ((r : ℂ) - (m + ε * Complex.I)) * (r - (m - ε * Complex.I)) =
        ε ^ 2 * (1 + ((r - m) / ε) ^ 2) := by
      field_simp
      linear_combination (-(ε : ℂ) ^ 2) * Complex.I_sq
    rw [div_sub_div _ _ (hne1 r) (hne2 r), hprod]
    push_cast
    field_simp
    ring
  have hint (p : ℂ) (hp : ∀ r : ℝ, (r : ℂ) - p ≠ 0) : IntervalIntegrable
      (fun r : ℝ => 1 / ((r : ℂ) - p)) MeasureTheory.volume c d :=
    (continuous_const.div (by fun_prop) hp).intervalIntegrable _ _
  rw [← intervalIntegral.integral_sub (hint _ hne1) (hint _ hne2),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hderiv r)
      ((hint _ hne1).sub (hint _ hne2))]
  push_cast
  ring

/-- The logarithmic integral jumps across the segment. -/
private lemma not_eventually_loopIntegral_eq {γ γ' : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hγ : ∀ t, HasDerivAt γ (γ' t) t) (hγ' : Continuous γ')
    (ha : (γ a).im = 0) (hb : (γ b).im = 0) {m : ℝ} (hm : m ∈ Ioo (γ a).re (γ b).re)
    (hmγ : (m : ℂ) ∉ γ '' Icc a b) :
    ¬ ∀ᶠ ε : ℝ in 𝓝[>] 0,
      loopIntegral γ γ' a b (m + ε * Complex.I) = loopIntegral γ γ' a b (m - ε * Complex.I) := by
  -- Let `J ε` be the difference of the integrals along the real segment, around `m + ε i` and
  -- around `m - ε i`. As `ε → 0`, the point `m + ε i` sees the segment under an angle that tends
  -- to `π`, so `J ε → 2 π i`. If the loop integrals at `m ± ε i` were equal, `J ε` would also be
  -- the difference of the integrals along the curve; that one tends to `0`, because the curve
  -- stays away from `m`.
  intro h
  let J : ℝ → ℂ := fun ε =>
    (∫ r in (γ a).re..(γ b).re, 1 / ((r : ℂ) - (m + ε * Complex.I))) -
      ∫ r in (γ a).re..(γ b).re, 1 / ((r : ℂ) - (m - ε * Complex.I))
  have hJ : Tendsto J (𝓝[>] 0)
      (𝓝 (2 * Complex.I * ((Real.pi / 2 - -(Real.pi / 2) : ℝ) : ℂ))) := by
    have htop : Tendsto (fun ε => Real.arctan (((γ b).re - m) / ε)) (𝓝[>] 0)
        (𝓝 (Real.pi / 2)) :=
      (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
        ((tendsto_inv_nhdsGT_zero.const_mul_atTop (sub_pos.2 hm.2)).congr fun ε =>
          (div_eq_mul_inv _ _).symm)
    have hbot : Tendsto (fun ε => Real.arctan (((γ a).re - m) / ε)) (𝓝[>] 0)
        (𝓝 (-(Real.pi / 2))) :=
      (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot).comp
        ((tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg (sub_neg.2 hm.1)).congr fun ε =>
          (div_eq_mul_inv _ _).symm)
    refine (((Complex.continuous_ofReal.tendsto _).comp (htop.sub hbot)).const_mul
      (2 * Complex.I)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (integral_segment_sub_integral_segment _ _ m hε).symm
  have hJ_zero : Tendsto J (𝓝[>] 0) (𝓝 (0 - 0)) := by
    -- the integrals along the curve differ by two logarithms, one for each end point `c`
    have hlog (c : ℝ) (hc : c ≠ m) : Tendsto (fun ε : ℝ =>
        Complex.log (((c : ℂ) - (m + ε * Complex.I)) / (c - (m - ε * Complex.I)))) (𝓝[>] 0)
        (𝓝 0) := by
      have hne : (c : ℂ) - m ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hc)
      have hlog_cont : ContinuousAt (fun ε : ℝ =>
          Complex.log (((c : ℂ) - (m + ε * Complex.I)) / (c - (m - ε * Complex.I)))) 0 := by
        refine ContinuousAt.clog
          (ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using hne)) ?_
        simp [div_self hne]
      simpa [ContinuousAt, div_self hne] using hlog_cont.tendsto.mono_left nhdsWithin_le_nhds
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 (isCompact_Icc.image
      (continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt)).isClosed.isOpen_compl _ hmγ
    refine ((hlog _ hm.2.ne').sub (hlog _ hm.1.ne)).congr' ?_
    filter_upwards [h, Ioo_mem_nhdsGT hρ] with ε hε hερ
    have hcurve := integral_div_sub_sub hab (fun t _ => hγ t) hγ'.continuousOn
      (p := m + ε * Complex.I) (q := m - ε * Complex.I) fun t ht hmem => by
        refine hball ((convex_ball (m : ℂ) ρ).segment_subset ?_ ?_ hmem) ⟨t, ht, rfl⟩ <;>
          simpa [abs_of_pos hερ.1] using hερ.2
    rw [ofReal_re_of_im_eq_zero ha, ofReal_re_of_im_eq_zero hb, ← hcurve]
    unfold loopIntegral at hε
    linear_combination hε
  have := tendsto_nhds_unique hJ hJ_zero
  simp [Complex.ext_iff, Real.pi_ne_zero] at this

/-- Just above, or just below, a set `S` of real points near which the curve does not come from
that side, the logarithmic integral takes a single value. -/
private lemma eventually_loopIntegral_eq {γ γ' : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hγ : ∀ t, HasDerivAt γ (γ' t) t) (hγ' : Continuous γ')
    (ha : (γ a).im = 0) (hb : (γ b).im = 0) (hle : (γ a).re ≤ (γ b).re) (σ : ℝ)
    (hσ : σ ≠ 0) {S : Set ℝ} (hS : IsPreconnected S)
    (h : ∀ m ∈ S, ∃ ρ > 0, ∀ z : ℂ, dist z m < ρ → 0 < σ * z.im → z ∉ loop γ a b)
    {m₀ m : ℝ} (hm₀ : m₀ ∈ S) (hm : m ∈ S) :
    ∃ ρ > 0, ∀ z : ℂ, dist z m < ρ → 0 < σ * z.im → ∀ᶠ ε : ℝ in 𝓝[>] 0,
      loopIntegral γ γ' a b (m₀ + (σ * ε : ℝ) * Complex.I) = loopIntegral γ γ' a b z := by
  -- The sign `σ` selects a side of the real axis. Each point of `S` is the centre of a half disc on
  -- that side that avoids the curve, so the integral is constant on the half disc. Let `P x ε` be
  -- the point at height `σ ε` over `x`. As `x` moves along the connected set `S`, the value at
  -- `P x ε` for small `ε` cannot change, since nearby points lie in a common half disc.
  have hhalf {m ρ : ℝ} (hρ : ∀ z : ℂ, dist z m < ρ → 0 < σ * z.im → z ∉ loop γ a b) {z w : ℂ}
      (hz : dist z m < ρ ∧ 0 < σ * z.im) (hw : dist w m < ρ ∧ 0 < σ * w.im) :
      loopIntegral γ γ' a b z = loopIntegral γ γ' a b w := by
    exact loopIntegral_eq_of_isPreconnected hab hγ hγ' ha hb hle
      ((convex_ball (m : ℂ) ρ).inter
        ((convex_Ioi (0 : ℝ)).linear_preimage (σ • Complex.imLm))).isPreconnected
      (disjoint_left.2 fun z hz => hρ z hz.1 hz.2) hz hw
  let P (x ε : ℝ) : ℂ := x + (σ * ε : ℝ) * Complex.I
  -- for small `ε`, the point `P x ε` is in every half disc whose base contains `x`
  have hP {x m ρ : ℝ} (hx : x ∈ Metric.ball m ρ) :
      ∀ᶠ ε : ℝ in 𝓝[>] 0, dist (P x ε) m < ρ ∧ 0 < σ * (P x ε).im := by
    have hlim : Tendsto (fun ε => dist (P x ε) m) (𝓝[>] 0) (𝓝 (dist (P x 0) m)) :=
      (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    filter_upwards [hlim.eventually_lt_const (show dist (P x 0) m < ρ by
      simpa [P, Complex.isometry_ofReal.dist_eq] using hx), self_mem_nhdsWithin]
      with ε hε (hε0 : 0 < ε)
    exact ⟨hε, by simpa [P, ← mul_assoc] using mul_pos (mul_self_pos.2 hσ) hε0⟩
  -- slide from `m₀` to `m` along `S`
  have hslide : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      loopIntegral γ γ' a b (P m₀ ε) = loopIntegral γ γ' a b (P m ε) := by
    refine hS.induction₂ (fun x y : ℝ => ∀ᶠ ε : ℝ in 𝓝[>] 0,
      loopIntegral γ γ' a b (P x ε) = loopIntegral γ γ' a b (P y ε)) (fun x hx => ?_)
      (fun _ _ _ _ _ _ h h' => by filter_upwards [h, h'] with ε h h' using h.trans h')
      (fun _ _ _ _ h => by filter_upwards [h] with ε h using h.symm) hm₀ hm
    obtain ⟨ρ, hρ, hρ'⟩ := h x hx
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hρ)] with y hy
    filter_upwards [hP (Metric.mem_ball_self hρ), hP hy] with ε hxε hyε
    exact hhalf hρ' hxε hyε
  -- every point of the half disc at `m` has the same value as `P m ε`
  obtain ⟨ρ, hρ, hρ'⟩ := h m hm
  refine ⟨ρ, hρ, fun z hz hz' => ?_⟩
  filter_upwards [hslide, hP (Metric.mem_ball_self hρ)] with ε hε hmε
  exact hε.trans (hhalf hρ' hmε ⟨hz, hz'⟩)

/-- If the curve comes to a real point `m` only from one side of the real axis, then the half disc
at `m` on the other side (`σ = 1` above, `σ = -1` below) avoids the loop. -/
private lemma exists_halfDisc_disjoint_loop {γ : ℝ → ℂ} (hγ : Continuous γ) {a b σ m : ℝ}
    (h : ∀ τ ∈ Icc a b, γ τ = m → ∀ᶠ t in 𝓝 τ, t ∈ Icc a b → σ * (γ t).im ≤ 0) :
    ∃ ρ > 0, ∀ z : ℂ, dist z m < ρ → 0 < σ * z.im → z ∉ loop γ a b := by
  -- By compactness of `[a, b]` it is enough to look at `z` near `m` and `t` near a fixed `τ`.
  -- Either `γ τ ≠ m`, and then `z ≠ γ t`, or `γ τ = m`, and then `γ t` is on the other side.
  have hcurve : ∀ᶠ z : ℂ in 𝓝 (m : ℂ), ∀ t ∈ Icc a b, t ∈ Icc a b → 0 < σ * z.im → γ t ≠ z := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun τ hτ => ?_
    by_cases hτm : γ τ = m
    · filter_upwards [continuousAt_snd.eventually (h τ hτ hτm)] with ⟨z, t⟩ hside ht hz heq
      exact (heq ▸ hz).not_ge (hside ht)
    · filter_upwards [(isOpen_ne_fun (hγ.comp continuous_snd) continuous_fst).mem_nhds hτm]
        with x hx _ _ using hx
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 hcurve
  refine ⟨ρ, hρ, fun z hz hz' => ?_⟩
  rintro (⟨t, ht, hγt⟩ | ⟨r, -, rfl⟩)
  · exact hball hz t ht ht hz' hγt
  · simp at hz'

/-- A curve that crosses the real axis upward is below it just before and above it just after. -/
private lemma eventually_im_of_upward {γ : ℝ → ℂ} {v : ℂ} {τ : ℝ} (hγ : HasDerivAt γ v τ)
    (h0 : (γ τ).im = 0) (hv : 0 < v.im) :
    (∀ᶠ t in 𝓝[<] τ, (γ t).im < 0) ∧ ∀ᶠ t in 𝓝[>] τ, 0 < (γ t).im := by
  have hd : HasDerivAt (fun t => (γ t).im) v.im τ := Complex.imCLM.hasFDerivAt.comp_hasDerivAt τ hγ
  have hsign : ∀ᶠ t in 𝓝 τ, SignType.sign (γ t).im = SignType.sign (t - τ) :=
    eventually_nhdsWithin_sign_eq_of_deriv_pos (by rw [hd.deriv]; exact hv) h0
  constructor
  · filter_upwards [nhdsWithin_le_nhds hsign, self_mem_nhdsWithin] with t h (ht : t < τ)
    rwa [sign_neg (sub_neg.2 ht), sign_eq_neg_one_iff] at h
  · filter_upwards [nhdsWithin_le_nhds hsign, self_mem_nhdsWithin] with t h (ht : τ < t)
    rwa [sign_pos (sub_pos.2 ht), sign_eq_one_iff] at h

/-- The times in `[s, t]` at which a curve meets the real segment `[α, β]` form a compact set. In
particular there is a first and a last one. -/
private lemma isCompact_crossings {γ : ℝ → ℂ} (hγ : Continuous γ) (s t α β : ℝ) :
    IsCompact (Icc s t ∩ {r | (γ r).im = 0 ∧ (γ r).re ∈ Icc α β}) :=
  isCompact_Icc.inter_right ((isClosed_eq (by fun_prop) continuous_const).inter
    (isClosed_Icc.preimage (by fun_prop)))

/-- **Successive crossings are monotone.** Let an injective curve cross the real segment `[α, β]`
only upward. If it crosses at time `a` and next at time `b`, further to the right, then every later
crossing is further to the right still. -/
private lemma re_lt_of_crossing {γ γ' : ℝ → ℂ} (hγ : ∀ t, HasDerivAt γ (γ' t) t)
    (hγ' : Continuous γ') (hinj : Function.Injective γ) {α β : ℝ}
    (hup : ∀ t, (γ t).im = 0 → (γ t).re ∈ Icc α β → 0 < (γ' t).im)
    {a b : ℝ} (hab : a < b)
    (ha : (γ a).im = 0) (ha' : (γ a).re ∈ Icc α β)
    (hb : (γ b).im = 0) (hb' : (γ b).re ∈ Icc α β)
    (hnext : ∀ t ∈ Ioo a b, (γ t).im = 0 → (γ t).re ∉ Icc α β)
    (hlt : (γ a).re < (γ b).re) {t : ℝ} (ht : b < t)
    (him : (γ t).im = 0) (hre : (γ t).re ∈ Icc α β) :
    (γ b).re < (γ t).re := by
  -- Close the arc `γ [a, b]` by the real segment from `γ b` back to `γ a`. The logarithmic integral
  -- around this loop is constant along every path that avoids the loop, but its values just above
  -- and just below the segment differ. Suppose the curve returns to the section left of `γ b`, and
  -- let `s` be the first time it does so. Between `b` and `s` the curve avoids the loop. Just after
  -- `b` it is above the section, and just before `s` it is below: a contradiction.
  by_contra! hle
  have hcont : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt
  have hside τ (h0 : (γ τ).im = 0) (h1 : (γ τ).re ∈ Icc α β) :=
    eventually_im_of_upward (hγ τ) h0 (hup τ h0 h1)
  -- Step 1: the first return `s`, and the arc from `b` to `s` avoids the loop
  obtain ⟨η, hη, hη_above⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' ht).1 (hside b hb hb').2
  have hηt : η ≤ t := by
    by_contra! h
    exact (hη_above ⟨ht, h⟩ : 0 < (γ t).im).ne' him
  obtain ⟨s, ⟨hsI, hs0, hsα, hsb⟩, hs_first⟩ :=
    (isCompact_crossings hcont η t α (γ b).re).exists_isLeast ⟨t, ⟨hηt, le_rfl⟩, him, hre.1, hle⟩
  have hbs : b < s := lt_of_lt_of_le hη hsI.1
  have hs_left : (γ s).re < (γ b).re := hsb.lt_of_ne fun h =>
    hbs.ne' (hinj (Complex.ext h (hs0.trans hb.symm)))
  have hdisj : Disjoint (γ '' Ioo b s) (loop γ a b) := by
    rw [disjoint_left]
    rintro _ ⟨r, hr, rfl⟩ (⟨τ, hτ, h⟩ | ⟨x, hx, h⟩)
    · exact (hτ.2.trans_lt hr.1).ne (hinj h)
    · have hr0 : (γ r).im = 0 := by rw [← h, Complex.ofReal_im]
      rcases lt_or_ge r η with h' | h'
      · exact (hη_above ⟨hr.1, h'⟩ : 0 < (γ r).im).ne' hr0
      · exact hr.2.not_ge (hs_first
          ⟨⟨h', hr.2.le.trans hsI.2⟩, hr0, by
            rw [← h, Complex.ofReal_re]; exact ⟨ha'.1.trans hx.1, hx.2⟩⟩)
  -- Step 2: the arc `γ [a, b]` meets the section at its ends only. So it does not reach the points
  -- right of `γ a` from above, nor the points left of `γ b` from below.
  have hends {m τ : ℝ} (hm : m ∈ Icc α β) (hτ : τ ∈ Icc a b) (h : γ τ = m) : τ = a ∨ τ = b := by
    by_contra! hne
    exact hnext τ ⟨hτ.1.lt_of_ne' hne.1, hτ.2.lt_of_ne hne.2⟩ (by simp [h]) (by simpa [h] using hm)
  have habove m (hm : m ∈ Ioc (γ a).re β) :
      ∃ ρ > 0, ∀ z : ℂ, dist z m < ρ → 0 < (1 : ℝ) * z.im → z ∉ loop γ a b := by
    refine exists_halfDisc_disjoint_loop hcont fun τ hτ hτm => ?_
    obtain rfl | rfl := hends ⟨ha'.1.trans hm.1.le, hm.2⟩ hτ hτm
    · exact absurd (by simp [hτm]) hm.1.ne
    · filter_upwards [eventually_nhdsWithin_iff.1 (hside τ hb hb').1] with r hr hrI
      rcases hrI.2.eq_or_lt with rfl | h
      · simp [hb]
      · simpa using (hr h).le
  have hbelow m (hm : m ∈ Ico α (γ b).re) :
      ∃ ρ > 0, ∀ z : ℂ, dist z m < ρ → 0 < (-1 : ℝ) * z.im → z ∉ loop γ a b := by
    refine exists_halfDisc_disjoint_loop hcont fun τ hτ hτm => ?_
    obtain rfl | rfl := hends ⟨hm.1, hm.2.le.trans hb'.2⟩ hτ hτm
    · filter_upwards [eventually_nhdsWithin_iff.1 (hside τ ha ha').2] with r hr hrI
      rcases hrI.1.eq_or_lt with rfl | h
      · simp [ha]
      · simpa using (hr h).le
    · exact absurd (by simp [hτm]) hm.2.ne'
  -- Step 3: fix `m₀` inside the segment. At a point `γ t₂` just after `b` the integral has its
  -- value just above `m₀`, and at a point `γ t₃` just before `s` its value just below `m₀`.
  obtain ⟨m₀, hm₀⟩ := exists_between hlt
  obtain ⟨ρ, hρ, hval_above⟩ := eventually_loopIntegral_eq hab.le hγ hγ' ha hb hlt.le 1
    (by norm_num) isPreconnected_Ioc habove (m₀ := m₀) (m := (γ b).re)
    ⟨hm₀.1, hm₀.2.le.trans hb'.2⟩ ⟨hlt, hb'.2⟩
  obtain ⟨ρ', hρ', hval_below⟩ := eventually_loopIntegral_eq hab.le hγ hγ' ha hb hlt.le (-1)
    (by norm_num) isPreconnected_Ico hbelow (m₀ := m₀) (m := (γ s).re)
    ⟨ha'.1.trans hm₀.1.le, hm₀.2⟩ ⟨hsα, hs_left⟩
  rw [ofReal_re_of_im_eq_zero hb] at hval_above
  rw [ofReal_re_of_im_eq_zero hs0] at hval_below
  have hnear {r ρ : ℝ} (hρ : 0 < ρ) : ∀ᶠ t in 𝓝 r, dist (γ t) (γ r) < ρ :=
    hcont.continuousAt.eventually (Metric.ball_mem_nhds _ hρ)
  obtain ⟨t₂, ⟨ht₂_above, ht₂_near⟩, ht₂⟩ := (((hside b hb hb').2.and
    (nhdsWithin_le_nhds (hnear hρ))).and (Ioo_mem_nhdsGT hbs)).exists
  obtain ⟨t₃, ⟨ht₃_below, ht₃_near⟩, ht₃⟩ := (((hside s hs0 ⟨hsα, hsb.trans hb'.2⟩).1.and
    (nhdsWithin_le_nhds (hnear hρ'))).and (Ioo_mem_nhdsLT hbs)).exists
  -- Step 4: the two values agree along the arc from `t₂` to `t₃`, against the jump at `m₀`
  have hsame : loopIntegral γ γ' a b (γ t₂) = loopIntegral γ γ' a b (γ t₃) :=
    loopIntegral_eq_of_isPreconnected hab.le hγ hγ' ha hb hlt.le
      (isPreconnected_Ioo.image _ hcont.continuousOn) hdisj ⟨t₂, ht₂, rfl⟩ ⟨t₃, ht₃, rfl⟩
  have hm₀γ : (m₀ : ℂ) ∉ γ '' Icc a b := by
    rintro ⟨τ, hτ, hτm⟩
    obtain rfl | rfl := hends ⟨ha'.1.trans hm₀.1.le, hm₀.2.le.trans hb'.2⟩ hτ hτm
    exacts [hm₀.1.ne (by simp [hτm]), hm₀.2.ne' (by simp [hτm])]
  refine not_eventually_loopIntegral_eq hab.le hγ hγ' ha hb hm₀ hm₀γ ?_
  filter_upwards [hval_above _ ht₂_near (by simpa using ht₂_above),
    hval_below _ ht₃_near (by simpa using ht₃_below)] with ε h_above h_below
  simpa [sub_eq_add_neg] using h_above.trans (hsame.trans h_below.symm)

/-- A curve that moves upward near `y` crosses the real axis whenever it comes close to `y`. -/
private lemma exists_im_eq_zero_of_dist_lt {γ γ' : ℝ → ℂ}
    (hγ : ∀ t, HasDerivAt γ (γ' t) t)
    {δ M κ : ℝ}
    (hM : ∀ t, ‖γ' t‖ ≤ M)
    (hup : ∀ t, ‖γ t‖ ≤ δ → 1 / 2 ≤ (γ' t).im)
    {y : ℂ}
    (hy : y.im = 0)
    (hκ : 0 < κ)
    (hδ : ‖y‖ + κ * (1 + 2 * M) ≤ δ)
    {t : ℝ}
    (ht : dist (γ t) y < κ) :
    ∃ t', |t' - t| ≤ 2 * κ ∧ (γ t').im = 0 ∧ dist (γ t') y ≤ κ * (1 + 2 * M) := by
  -- At time `t` the height of the curve is less than `κ` in absolute value. Over the time interval
  -- `[t - 2 κ, t + 2 κ]` the curve stays in the region where its height grows at rate at least
  -- `1 / 2`. So the height is negative at the left end, positive at the right end, and zero in
  -- between.
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  -- the curve stays close to `y`, since its speed is at most `M`
  have hstay r (hr : |r - t| ≤ 2 * κ) : dist (γ r) y ≤ κ * (1 + 2 * M) := by
    have hspeed : dist (γ r) (γ t) ≤ M * |r - t| := by
      rw [dist_eq_norm]
      exact convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun x _ => (hγ x).hasDerivWithinAt) (fun x _ => hM x) (mem_univ t) (mem_univ r)
    calc dist (γ r) y ≤ dist (γ r) (γ t) + dist (γ t) y := dist_triangle _ _ _
      _ ≤ M * (2 * κ) + κ := by gcongr; exact hspeed.trans (by gcongr)
      _ = κ * (1 + 2 * M) := by ring
  have him (r : ℝ) : HasDerivAt (fun t => (γ t).im) (γ' r).im r :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt r (hγ r)
  have hcont : Continuous fun t => (γ t).im :=
    continuous_iff_continuousAt.2 fun r => (him r).continuousAt
  -- so its height grows at rate at least `1 / 2`
  have hgrow : ∀ r ∈ Icc (t - 2 * κ) (t + 2 * κ), ∀ r' ∈ Icc (t - 2 * κ) (t + 2 * κ), r ≤ r' →
      1 / 2 * (r' - r) ≤ (γ r').im - (γ r).im := by
    refine (convex_Icc _ _).mul_sub_le_image_sub_of_le_deriv hcont.continuousOn
      (fun r _ => (him r).differentiableAt.differentiableWithinAt) fun r hr => ?_
    rw [interior_Icc] at hr
    rw [(him r).deriv]
    refine hup r ?_
    calc ‖γ r‖ ≤ ‖y‖ + dist (γ r) y := by
          rw [dist_eq_norm]; exact norm_le_norm_add_norm_sub' _ _
      _ ≤ ‖y‖ + κ * (1 + 2 * M) := by
          gcongr; exact hstay r (abs_le.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩)
      _ ≤ δ := hδ
  have hsmall : |(γ t).im| < κ :=
    calc |(γ t).im| = |(γ t - y).im| := by rw [Complex.sub_im, hy, sub_zero]
      _ ≤ dist (γ t) y := by rw [dist_eq_norm]; exact Complex.abs_im_le_norm _
      _ < κ := ht
  rw [abs_lt] at hsmall
  -- the height changes sign between the two ends
  have hmem : t ∈ Icc (t - 2 * κ) (t + 2 * κ) := ⟨by linarith, by linarith⟩
  have hleft := hgrow _ (left_mem_Icc.2 (by linarith)) t hmem hmem.1
  have hright := hgrow t hmem _ (right_mem_Icc.2 (by linarith)) hmem.2
  obtain ⟨t', ht', h0⟩ := intermediate_value_Icc (by linarith : t - 2 * κ ≤ t + 2 * κ)
    hcont.continuousOn (show (0 : ℝ) ∈ Icc _ _ from ⟨by linarith, by linarith⟩)
  have habs : |t' - t| ≤ 2 * κ := abs_le.2 ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
  exact ⟨t', habs, h0, hstay t' habs⟩

/-- **An injective curve accumulates at most once on a transversal section.** Let an injective
curve have bounded velocity and move upward near `0`. Then it has at most one cluster point, as
`t → ∞`, on the real axis near `0`. -/
private lemma eq_of_mapClusterPt_of_injective {γ γ' : ℝ → ℂ}
    (hγ : ∀ t, HasDerivAt γ (γ' t) t)
    (hγ' : Continuous γ')
    (hinj : Function.Injective γ)
    {δ M : ℝ}
    (hM : ∀ t, ‖γ' t‖ ≤ M)
    (hup : ∀ t, ‖γ t‖ ≤ δ → 1 / 2 ≤ (γ' t).im)
    {y z : ℂ}
    (hy : y.im = 0)
    (hz : z.im = 0)
    (hyδ : ‖y‖ < δ)
    (hzδ : ‖z‖ < δ)
    (hyγ : MapClusterPt y atTop γ)
    (hzγ : MapClusterPt z atTop γ) :
    y = z := by
  -- Suppose `y` is left of `z`, and let `c` be their midpoint. The curve crosses the section near
  -- `y`, later near `z`, and later near `y` again. Somewhere on the way to `z` there are two
  -- successive crossings, at times `u < v`, with `γ u` left of `c` and `γ v` right of `c`. By
  -- monotonicity every crossing after `v` is right of `c`. This excludes the return near `y`.
  wlog hlt : y.re < z.re generalizing y z
  · rcases (not_lt.1 hlt).eq_or_lt with h | h
    · exact Complex.ext h.symm (hy.trans hz.symm)
    · exact (this hz hy hzδ hyδ hzγ hyγ h).symm
  exfalso
  have hcont : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt
  -- the curve crosses the section `[-δ, δ]` only upward
  have hup' t (h0 : (γ t).im = 0) (h1 : (γ t).re ∈ Icc (-δ) δ) : 0 < (γ' t).im := by
    linarith [hup t (by rw [← Complex.abs_re_eq_norm.2 h0]; exact abs_le.2 h1)]
  -- the curve crosses the section near each cluster point at arbitrarily large times
  have hcross {w : ℂ} (hw : w.im = 0) (hwδ : ‖w‖ < δ) (hwγ : MapClusterPt w atTop γ) {ε : ℝ}
      (hε : 0 < ε) (T : ℝ) :
      ∃ t > T, (γ t).im = 0 ∧ (γ t).re ∈ Icc (-δ) δ ∧ |(γ t).re - w.re| < ε := by
    obtain ⟨κ, hκ, hκ_lt⟩ := exists_pos_mul_lt (lt_min hε (sub_pos.2 hwδ)) (1 + 2 * M)
    rw [mul_comm, lt_min_iff] at hκ_lt
    obtain ⟨t, ht, htT⟩ := ((mapClusterPt_iff_frequently.1 hwγ _ (Metric.ball_mem_nhds w hκ)
      ).and_eventually (eventually_gt_atTop (T + 2 * κ))).exists
    obtain ⟨t', htt', h0, hdist⟩ :=
      exists_im_eq_zero_of_dist_lt hγ hM hup hw hκ (by linarith) ht
    refine ⟨t', by linarith [(abs_le.1 htt').1], h0, abs_le.1 ?_, ?_⟩
    · calc |(γ t').re| ≤ ‖γ t'‖ := Complex.abs_re_le_norm _
        _ ≤ ‖w‖ + dist (γ t') w := by rw [dist_eq_norm]; exact norm_le_norm_add_norm_sub' _ _
        _ ≤ δ := by linarith
    · calc |(γ t').re - w.re| ≤ dist (γ t') w := by
            rw [dist_eq_norm, ← Complex.sub_re]; exact Complex.abs_re_le_norm _
        _ < ε := by linarith
  -- a crossing at `t₁` left of the midpoint `c`, and a later one at `t₂` right of `c`
  set c := (y.re + z.re) / 2 with hc
  obtain ⟨t₁, -, ht₁0, ht₁δ, ht₁y⟩ := hcross hy hyδ hyγ (half_pos (sub_pos.2 hlt)) 0
  obtain ⟨t₂, ht₁₂, ht₂0, ht₂δ, ht₂z⟩ := hcross hz hzδ hzγ (half_pos (sub_pos.2 hlt)) t₁
  rw [abs_lt] at ht₁y ht₂z
  have ht₁c : (γ t₁).re < c := by linarith
  -- the first crossing `v` right of `c`
  obtain ⟨v, ⟨hvI, hv0, hvc, hvδ⟩, hv_first⟩ := (isCompact_crossings hcont t₁ t₂ c δ).exists_isLeast
    ⟨t₂, ⟨ht₁₂.le, le_rfl⟩, ht₂0, by linarith, ht₂δ.2⟩
  have hv : (γ v).re ∈ Icc (-δ) δ := ⟨by linarith [ht₁δ.1], hvδ⟩
  have ht₁v : t₁ < v := hvI.1.lt_of_ne fun h => (h ▸ ht₁c).not_ge hvc
  -- just before `v`, say on `(η, v)`, the curve is below the axis, so it does not cross
  obtain ⟨η, hηv, hη_below⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' ht₁v).1
    (eventually_im_of_upward (hγ v) hv0 (hup' v hv0 hv)).1
  have ht₁η : t₁ ≤ η := by
    by_contra! h
    exact (hη_below ⟨h, ht₁v⟩ : (γ t₁).im < 0).ne ht₁0
  -- the last crossing `u` before `v`; it is left of `c`
  obtain ⟨u, ⟨huI, hu0, huδ⟩, hu_last⟩ := (isCompact_crossings hcont t₁ η (-δ) δ).exists_isGreatest
    ⟨t₁, ⟨le_rfl, ht₁η⟩, ht₁0, ht₁δ⟩
  have huv : u < v := huI.2.trans_lt hηv
  have huc : (γ u).re < c := by
    by_contra! h
    exact huv.not_ge (hv_first ⟨⟨huI.1, huv.le.trans hvI.2⟩, hu0, h, huδ.2⟩)
  have hnext t (ht : t ∈ Ioo u v) (h0 : (γ t).im = 0) : (γ t).re ∉ Icc (-δ) δ := by
    intro h1
    rcases le_or_gt t η with h | h
    · exact ht.1.not_ge (hu_last ⟨⟨huI.1.trans ht.1.le, h⟩, h0, h1⟩)
    · exact (hη_below ⟨h, ht.2⟩ : (γ t).im < 0).ne h0
  -- every later crossing is right of `c`, but the curve returns near `y`
  obtain ⟨t, hvt, ht0, htδ, hty⟩ := hcross hy hyδ hyγ (half_pos (sub_pos.2 hlt)) v
  have : (γ v).re < (γ t).re :=
    re_lt_of_crossing hγ hγ' hinj hup' huv hu0 huδ hv0 hv hnext (huc.trans_le hvc) hvt ht0 htδ
  linarith [(abs_lt.1 hty).2]
