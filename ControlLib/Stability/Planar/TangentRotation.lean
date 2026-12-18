/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import ControlLib.Stability.Planar.SimpleClosedCurve
import all ControlLib.Stability.Planar.SimpleClosedCurve
import all ControlLib.Stability.Planar.WindingIntegral
public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Architect

/-!
# The tangent of a simple closed curve turns once
-/

@[expose] public section

-- these lemmas only serve the files that `import all` this one
set_option linter.privateModule false

open Filter Set Topology

/-- A continuous function on a connected set whose exponential is constant is constant. -/
private lemma eq_of_exp_eq_const {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsPreconnected S) {u : X → ℂ} (hu : ContinuousOn u S) {c : ℂ}
    (hc : ∀ x ∈ S, Complex.exp (u x) = c) {x y : X} (hx : x ∈ S) (hy : y ∈ S) : u x = u y := by
  refine hS.induction₂ (fun x y => u x = u y) (fun x hx => ?_)
    (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm) hx hy
  -- near `x`, the difference `u y - u x` is a logarithm of `1` with imaginary part below `π`,
  -- so it is zero
  filter_upwards [(hu x hx).eventually (Metric.ball_mem_nhds (u x) one_pos),
    self_mem_nhdsWithin] with y hy hyS
  have h1 : Complex.exp (u y - u x) = 1 := by
    rw [Complex.exp_sub, hc y hyS, hc x hx, div_self (hc x hx ▸ Complex.exp_ne_zero _)]
  have h2 : |(u y - u x).im| < 1 :=
    (Complex.abs_im_le_norm _).trans_lt (by rwa [← dist_eq_norm])
  have h3 := Real.pi_gt_three
  rw [abs_lt] at h2
  have := Complex.log_exp (x := u y - u x) (by linarith) (by linarith)
  rw [h1, Complex.log_one] at this
  exact (sub_eq_zero.1 this.symm).symm

namespace IsSimpleClosedCurve

variable {φ v : ℝ → ℂ} {T : ℝ}

/-- The mean velocity between two times. -/
private noncomputable def meanVelocity (v : ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  ∫ u in (0 : ℝ)..1, v (p.1 + u * (p.2 - p.1))

private lemma continuous_meanVelocity (hv : Continuous v) : Continuous (meanVelocity v) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) 0 1

private lemma mul_meanVelocity (h : IsSimpleClosedCurve φ v T) (p : ℝ × ℝ) :
    ((p.2 - p.1 : ℝ) : ℂ) * meanVelocity v p = φ p.2 - φ p.1 := by
  have hd u : HasDerivAt (fun u => φ (p.1 + u * (p.2 - p.1)))
      (((p.2 - p.1 : ℝ) : ℂ) * v (p.1 + u * (p.2 - p.1))) u := by
    have := (h.hasDerivAt (p.1 + u * (p.2 - p.1))).scomp u
      (((hasDerivAt_id' u).mul_const (p.2 - p.1)).const_add p.1)
    simpa [Function.comp_def] using this
  have hv := h.continuous_velocity
  rw [meanVelocity, ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp

private lemma meanVelocity_ne_zero (h : IsSimpleClosedCurve φ v T) {p : ℝ × ℝ}
    (hp : |p.2 - p.1| < T) : meanVelocity v p ≠ 0 := by
  intro h0
  -- the curve is at the same point at both times, so they differ by a multiple of the period
  have := h.mul_meanVelocity p
  rw [h0, mul_zero, eq_comm, sub_eq_zero] at this
  obtain ⟨n, hn⟩ := h.exists_eq_add_zsmul this
  -- being less than a period apart, the two times are equal
  have hT := h.period_pos
  have h1 : |(n : ℝ)| * T < T := by
    rwa [hn, add_sub_cancel_left, abs_mul, abs_of_pos hT] at hp
  have h2 : n = 0 := Int.abs_lt_one_iff.1 (by
    have : |(n : ℝ)| < 1 := by nlinarith
    exact_mod_cast this)
  -- but then the mean velocity is the velocity, which is not zero
  rw [show p = (p.1, p.1) from Prod.ext rfl (by rw [hn, h2]; simp), meanVelocity] at h0
  simp only [sub_self, mul_zero, add_zero, intervalIntegral.integral_const, sub_zero,
    one_smul] at h0
  exact h.velocity_ne_zero _ h0

/-- **The tangent of a simple closed curve turns once** (Hopf's Umlaufsatz): the turning of the
velocity, in terms of the winding integral `w` at the points just left of `φ 0`. -/
private theorem im_integral_div_velocity (h : IsSimpleClosedCurve φ v T) {v' : ℝ → ℂ}
    (hv' : ∀ t, HasDerivAt v (v' t) t) (hv'c : Continuous v') {w : ℂ}
    (hw : ∀ᶠ ε : ℝ in 𝓝[>] 0, windingIntegral φ v 0 T (φ 0 + ε * Complex.I * v 0) = w) :
    (∫ t in 0..T, v' t / v t).im = 2 * w.im - 2 * Real.pi := by
  /- Hopf's argument. The chord from `φ s` to `φ t` does not vanish while `0 < |t - s| < T`, so
  `φ t - φ s = (t - s) exp (l (s, t))` for a continuous `l`, and `exp (l (t, t)) = v t` on the
  diagonal. The turning of the velocity is therefore the change of `im l` from `(0, 0)` to `(T, T)`.
  * The chord from `φ t` to `φ T = φ 0` is opposite to the chord from `φ 0` to `φ t`, so
    `im l (t, T)` and `im l (0, t)` differ by a constant `k`. Together with the periodicity of `φ`
    this makes the turning of the velocity equal to `2 k`.
  * The chords from `φ 0` turn by `k` as `t` runs over the period. Moving their base point to
    `q = φ 0 + ε i v 0`, just left of the curve, adds a quarter turn at each end, so `φ` winds
    around `q` by `k + π`. -/
  have hT := h.period_pos
  have hv := h.continuous_velocity
  have hφ := h.continuous
  -- the pairs of times less than a period apart form a simply connected set
  set U : Set (ℝ × ℝ) := {p | |p.2 - p.1| < T} with hU
  have hUo : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  have hUsc : IsSimplyConnected U := by
    -- it is convex: a strip around the diagonal, the preimage of an interval under `t - s`
    have : ContractibleSpace U := Convex.contractibleSpace (by
      rw [show U = (fun p : ℝ × ℝ => p.2 - p.1) ⁻¹' Metric.ball 0 T by
        ext p; simp [hU, Real.norm_eq_abs]]
      exact (convex_ball (0 : ℝ) T).linear_preimage
        (LinearMap.snd ℝ ℝ ℝ - LinearMap.fst ℝ ℝ ℝ)) ⟨(0, 0), by simpa [hU] using hT⟩
    exact SimplyConnectedSpace.ofContractible U
  -- so the mean velocity has a continuous logarithm `l` there
  obtain ⟨l, hl, hlexp⟩ := Complex.exists_continuousOn_eqOn_exp_comp hUsc hUo
    (continuous_meanVelocity hv).continuousOn (by
      rintro ⟨p, hp, h0⟩; exact h.meanVelocity_ne_zero hp h0)
  have hlAt {g : ℝ → ℝ × ℝ} (hg : Continuous g) {t : ℝ} (ht : g t ∈ U) :
      ContinuousAt (fun t => l (g t)) t :=
    (hl.continuousAt (hUo.mem_nhds ht)).comp hg.continuousAt
  have hchord {s t : ℝ} (hst : (s, t) ∈ U) :
      ((t - s : ℝ) : ℂ) * Complex.exp (l (s, t)) = φ t - φ s := by
    rw [← h.mul_meanVelocity (s, t)]
    exact congrArg _ (hlexp hst)
  have hdiag t : (t, t) ∈ U := by simpa [hU] using hT
  have hexpdiag t : Complex.exp (l (t, t)) = v t := by
    have := hlexp (hdiag t)
    rw [Function.comp_apply] at this
    rw [this, meanVelocity]
    simp
  -- the turning of the velocity is the change of `l` along the diagonal
  have hturn : ∫ t in 0..T, v' t / v t = l (T, T) - l (0, 0) :=
    IsC1Curve.integral_div_eq_sub (l := fun t => l (t, t))
      ⟨hT.le, hv.continuousOn, fun t _ => hv' t, hv'c.continuousOn⟩
      (fun t _ => (hlAt (g := fun t => (t, t)) (by fun_prop) (hdiag t)).continuousWithinAt)
      fun t _ => hexpdiag t
  -- logarithms of the chords `φ t - φ 0` and `φ 0 - φ t` inside the period
  have hU0 {t : ℝ} (ht : t ∈ Ioo 0 T) : (0, t) ∈ U := by
    simpa [hU, abs_of_pos ht.1] using ht.2
  have hUT {t : ℝ} (ht : t ∈ Ioo 0 T) : (t, T) ∈ U := by
    simpa [hU, abs_of_pos (sub_pos.2 ht.2)] using ht.1
  have hexp0 t (ht : t ∈ Ioo 0 T) : Complex.exp (l (0, t) + Real.log t) = φ t - φ 0 := by
    rw [← hchord (hU0 ht), Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log ht.1, sub_zero,
      mul_comm]
  have hexpT t (ht : t ∈ Ioo 0 T) :
      Complex.exp (l (t, T) + Real.log (T - t)) = φ 0 - φ t := by
    rw [show φ 0 - φ t = φ T - φ t by rw [h.apply_zero], ← hchord (hUT ht), Complex.exp_add,
      ← Complex.ofReal_exp, Real.exp_log (sub_pos.2 ht.2), mul_comm]
  have hcont0 : ContinuousOn (fun t => l (0, t) + Real.log t) (Ioo 0 T) := fun t ht =>
    ((hlAt (g := fun t => (0, t)) (by fun_prop) (hU0 ht)).add
      (Complex.continuous_ofReal.continuousAt.comp
        (Real.continuousAt_log ht.1.ne'))).continuousWithinAt
  have hcontT : ContinuousOn (fun t => l (t, T) + Real.log (T - t)) (Ioo 0 T) := fun t ht =>
    ((hlAt (g := fun t => (t, T)) (by fun_prop) (hUT ht)).add
      (Complex.continuous_ofReal.continuousAt.comp
        ((continuousAt_const.sub continuousAt_id).log (sub_pos.2 ht.2).ne'))).continuousWithinAt
  have hne0 t (ht : t ∈ Ioo 0 T) : φ t - φ 0 ≠ 0 := hexp0 t ht ▸ Complex.exp_ne_zero _
  -- the two chords are opposite, so their arguments differ by a constant `k`
  obtain ⟨k, hk⟩ : ∃ k : ℝ, ∀ t ∈ Ioo 0 T, (l (t, T)).im = (l (0, t)).im + k := by
    have hopposite t (ht : t ∈ Ioo 0 T) : Complex.exp
        ((l (t, T) + Real.log (T - t)) - (l (0, t) + Real.log t)) = -1 := by
      rw [Complex.exp_sub, hexp0 t ht, hexpT t ht, ← neg_sub, neg_div, div_self (hne0 t ht)]
    refine ⟨(l (T / 2, T) - l (0, T / 2)).im, fun t ht => ?_⟩
    have := congrArg Complex.im (eq_of_exp_eq_const isPreconnected_Ioo (hcontT.sub hcont0)
      hopposite ht (y := T / 2) ⟨by linarith, by linarith⟩)
    simp only [Pi.sub_apply, Complex.sub_im, Complex.add_im, Complex.ofReal_im] at this ⊢
    linarith
  -- by periodicity, the chords over `[0, T - r]` and `[-r, 0]` are opposite with the same `k`
  have hperiodic r (hr : r ∈ Ioo 0 T) : (l (0, T - r)).im = (l (-r, 0)).im + k := by
    have hU1 s : (s, T - r + s) ∈ U := by
      change |T - r + s - s| < T
      rw [add_sub_cancel_right, abs_of_pos (sub_pos.2 hr.2)]; linarith [hr.1]
    have hU2 s : (s - r, s) ∈ U := by
      change |s - (s - r)| < T
      rw [sub_sub_cancel, abs_of_pos hr.1]; exact hr.2
    have hratio s (_ : s ∈ univ) :
        Complex.exp (l (s, T - r + s) - l (s - r, s)) = -(r / (T - r) : ℝ) := by
      have h1 := hchord (hU1 s)
      have h2 := hchord (hU2 s)
      rw [show T - r + s = s - r + T by ring, h.periodic, show s - r + T - s = T - r by ring] at h1
      rw [sub_sub_cancel] at h2
      have h3 : ((T - r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.2 hr.2).ne'
      rw [Complex.exp_sub, div_eq_iff (Complex.exp_ne_zero _), Complex.ofReal_div,
        show T - r + s = s - r + T by ring]
      field_simp
      linear_combination h1 + h2
    have hconst := eq_of_exp_eq_const isPreconnected_univ (fun s _ =>
      ((hlAt (g := fun s => (s, T - r + s)) (by fun_prop) (hU1 s)).sub
        (hlAt (g := fun s => (s - r, s)) (by fun_prop) (hU2 s))).continuousWithinAt)
      hratio (mem_univ r) (mem_univ 0)
    simp only [Pi.sub_apply, sub_self, zero_sub, add_zero, sub_add_cancel] at hconst
    have := congrArg Complex.im hconst
    rw [Complex.sub_im, Complex.sub_im, hk r hr] at this
    linarith
  -- letting `r → 0`, the velocity turns by `2 k`
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioo 0 (T / 2) := Ioo_mem_nhdsGT (half_pos hT)
  have hlim {g : ℝ → ℝ × ℝ} (hg : Continuous g) {p : ℝ × ℝ} (hp : g 0 = p) (hpU : p ∈ U) :
      Tendsto (fun r => l (g r)) (𝓝[>] 0) (𝓝 (l p)) := by
    subst hp
    exact (hlAt hg hpU).tendsto.mono_left nhdsWithin_le_nhds
  have hlim0 : Tendsto (fun r => l (0, r)) (𝓝[>] 0) (𝓝 (l (0, 0))) :=
    hlim (g := fun r => (0, r)) (by fun_prop) rfl (hdiag 0)
  have hlim0' : Tendsto (fun r => l (-r, 0)) (𝓝[>] 0) (𝓝 (l (0, 0))) :=
    hlim (g := fun r => (-r, 0)) (by fun_prop) (by simp) (hdiag 0)
  have hlimT : Tendsto (fun r => l (T - r, T)) (𝓝[>] 0) (𝓝 (l (T, T))) :=
    hlim (g := fun r => (T - r, T)) (by fun_prop) (by simp) (hdiag T)
  have him {f : ℝ → ℂ} {c : ℂ} (hf : Tendsto f (𝓝[>] 0) (𝓝 c)) :
      Tendsto (fun r => (f r).im) (𝓝[>] 0) (𝓝 c.im) := (Complex.continuous_im.tendsto c).comp hf
  have htotal : (l (T, T)).im = (l (0, 0)).im + k + k := by
    refine tendsto_nhds_unique (him hlimT)
      ((((him hlim0').add_const k).add_const k).congr' ?_)
    filter_upwards [hsmall] with r hr
    rw [hk (T - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩,
      hperiodic r ⟨hr.1, by linarith [hr.2]⟩]
  -- a point `q` just left of `φ 0`, with no point of the curve on the segment from `φ 0` to `q`
  obtain ⟨ε₀, hε₀, hne⟩ := h.exists_forall_ne
  obtain ⟨ε, hεw, hε, hε'⟩ := (hw.and (Ioo_mem_nhdsGT hε₀)).exists
  set q := φ 0 + ε * Complex.I * v 0 with hq
  have hneq t : φ t - q ≠ 0 := sub_ne_zero.2 (hne 0 t ε hε.ne' (by rwa [abs_of_pos hε])).symm
  have hslit t (ht : t ∈ Ioo 0 T) : (φ t - q) / (φ t - φ 0) ∈ Complex.slitPlane := by
    refine div_sub_mem_slitPlane ?_
    rw [segment_eq_image_lineMap]
    rintro ⟨r, hr, hr'⟩
    rw [AffineMap.lineMap_apply_module] at hr'
    have hφt : φ t = φ 0 + ((1 - r) * ε : ℝ) * Complex.I * v 0 := by
      rw [← hr', hq]; simp only [Complex.real_smul]; push_cast; ring
    rcases eq_or_ne ((1 - r) * ε) 0 with h0 | h0
    · rw [h0, Complex.ofReal_zero, zero_mul, zero_mul, add_zero] at hφt
      exact ht.1.ne' (h.injOn ⟨ht.1.le, ht.2⟩ ⟨le_rfl, hT⟩ hφt)
    · refine hne 0 t _ h0 ?_ hφt.symm
      rw [abs_mul, abs_of_pos hε]
      calc |1 - r| * ε ≤ 1 * ε := by
            gcongr; exact abs_le.2 ⟨by linarith [hr.2], by linarith [hr.1]⟩
        _ < ε₀ := by rwa [one_mul]
  -- the winding around `q` over `[r, T - r]`: the turning of the chords from `φ 0`, corrected by
  -- the angle at `φ t` between `q` and `φ 0`
  have hwinding : ∀ r ∈ Ioo 0 (T / 2), (∫ t in r..(T - r), v t / (φ t - q)).im =
      (l (0, T - r)).im + Complex.arg ((φ (T - r) - q) / (φ (T - r) - φ 0)) -
        ((l (0, r)).im + Complex.arg ((φ r - q) / (φ r - φ 0))) := by
    intro r hr
    have hsub : Icc r (T - r) ⊆ Ioo 0 T := fun t ht =>
      ⟨hr.1.trans_le ht.1, ht.2.trans_lt (by linarith [hr.1])⟩
    have hcurve : IsC1Curve (fun t => φ t - q) v r (T - r) :=
      ⟨by linarith [hr.2], (hφ.sub continuous_const).continuousOn,
        fun t _ => (h.hasDerivAt t).sub_const q, hv.continuousOn⟩
    rw [hcurve.integral_div_eq_sub (l := fun t => l (0, t) + Real.log t +
      Complex.log ((φ t - q) / (φ t - φ 0))) ?_ ?_]
    · simp [Complex.log_im]
    · exact (hcont0.mono hsub).add (ContinuousOn.clog
        ((hφ.sub continuous_const).continuousOn.div (hφ.sub continuous_const).continuousOn
          fun t ht => hne0 t (hsub ht)) fun t ht => hslit t (hsub ht))
    · intro t ht
      rw [Complex.exp_add, hexp0 t (hsub ht),
        Complex.exp_log (div_ne_zero (hneq t) (hne0 t (hsub ht))),
        mul_div_cancel₀ _ (hne0 t (hsub ht))]
  have hwinding_lim :
      Tendsto (fun r => (∫ t in r..(T - r), v t / (φ t - q)).im) (𝓝[>] 0) (𝓝 w.im) := by
    have hint a b : IntervalIntegrable (fun t => v t / (φ t - q)) MeasureTheory.volume a b :=
      (hv.div (hφ.sub continuous_const) hneq).intervalIntegrable a b
    have hprim : Continuous fun x => ∫ t in 0..x, v t / (φ t - q) :=
      intervalIntegral.continuous_primitive hint 0
    have hlim : Tendsto (fun r => (∫ t in 0..(T - r), v t / (φ t - q)) -
        ∫ t in 0..r, v t / (φ t - q)) (𝓝[>] 0) (𝓝 w) :=
      (((hprim.comp (continuous_const.sub continuous_id)).sub hprim).tendsto' 0 w
        (by simpa [windingIntegral] using hεw)).mono_left nhdsWithin_le_nhds
    refine (him hlim).congr fun r => ?_
    rw [intervalIntegral.integral_interval_sub_left (hint _ _) (hint _ _)]
  -- near `φ 0` the chord is `c r exp (z r)` with `c = ± 1`, and the angle between `q` and `φ 0`
  -- tends to a right angle, whose sign is that of `- c`
  have hangle {c : ℝ} (hc : c ≠ 0) {z : ℝ → ℂ} (hz : Tendsto z (𝓝[>] 0) (𝓝 (l (0, 0)))) :
      Tendsto (fun r : ℝ => Complex.arg ((c * r * Complex.exp (z r) - ε * Complex.I * v 0) /
        (c * r * Complex.exp (z r)))) (𝓝[>] 0) (𝓝 (Complex.arg (ε * -(Complex.I / c)))) := by
    have hcc : (c : ℂ) ≠ 0 := by exact_mod_cast hc
    have hlim : Tendsto (fun r : ℝ => (r : ℂ) - ε * Complex.I * v 0 / (c * Complex.exp (z r)))
        (𝓝[>] 0) (𝓝 (ε * -(Complex.I / c))) := by
      have hlim_r : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[>] 0) (𝓝 0) :=
        (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left nhdsWithin_le_nhds
      have hvalue : (ε * -(Complex.I / c) : ℂ) =
          0 - ε * Complex.I * v 0 / (c * Complex.exp (l (0, 0))) := by
        have := h.velocity_ne_zero 0
        rw [hexpdiag]
        field_simp
        ring
      rw [hvalue]
      exact hlim_r.sub (tendsto_const_nhds.div
        (((Complex.continuous_exp.tendsto _).comp hz).const_mul (c : ℂ))
        (mul_ne_zero hcc (Complex.exp_ne_zero _)))
    refine ((Complex.continuousAt_arg (Or.inr (by
      simp [Complex.div_ofReal_im, hε.ne', hc]))).tendsto.comp hlim).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    rw [Function.comp_apply, ← Complex.arg_real_mul (_ / _) hr]
    congr 1
    field_simp [Complex.exp_ne_zero (z r)]
  have hangle0 : Tendsto (fun r => Complex.arg ((φ r - q) / (φ r - φ 0))) (𝓝[>] 0)
      (𝓝 (-(Real.pi / 2))) := by
    have harg : Complex.arg (ε * -(Complex.I / (1 : ℝ))) = -(Real.pi / 2) := by
      rw [Complex.arg_real_mul _ hε, Complex.ofReal_one, div_one, Complex.arg_neg_I]
    refine harg ▸ (hangle one_ne_zero hlim0).congr' ?_
    filter_upwards [hsmall] with r hr
    have hchord_r := hchord (hU0 (t := r) ⟨hr.1, by linarith [hr.2]⟩)
    rw [sub_zero] at hchord_r
    rw [Complex.ofReal_one, one_mul, hchord_r, hq, sub_sub]
  have hangleT : Tendsto (fun r => Complex.arg ((φ (T - r) - q) / (φ (T - r) - φ 0))) (𝓝[>] 0)
      (𝓝 (Real.pi / 2)) := by
    have harg : Complex.arg (ε * -(Complex.I / (-1 : ℝ))) = Real.pi / 2 := by
      rw [Complex.arg_real_mul _ hε, Complex.ofReal_neg, Complex.ofReal_one, div_neg, div_one,
        neg_neg, Complex.arg_I]
    refine harg ▸ (hangle (neg_ne_zero.2 one_ne_zero) hlim0').congr' ?_
    filter_upwards [hsmall] with r hr
    have hchord_r : (r : ℂ) * Complex.exp (l (-r, 0)) = φ 0 - φ (T - r) := by
      have := hchord (s := -r) (t := 0) (by
        change |0 - -r| < T
        rw [zero_sub, neg_neg, abs_of_pos hr.1]; linarith [hr.2])
      rw [zero_sub, neg_neg] at this
      rw [this, show T - r = -r + T by ring, h.periodic]
    rw [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, neg_mul, hchord_r, neg_sub, hq,
      sub_sub]
  -- so the curve winds around `q` by `k + π`
  have hw_eq : w.im = k + Real.pi := by
    have hlim := (((him hlim0').add_const k).add hangleT).sub ((him hlim0).add hangle0)
    rw [show (l (0, 0)).im + k + Real.pi / 2 - ((l (0, 0)).im + -(Real.pi / 2)) = k + Real.pi by
      ring] at hlim
    refine tendsto_nhds_unique hwinding_lim (hlim.congr' ?_)
    filter_upwards [hsmall] with r hr
    rw [hwinding r hr, hperiodic r ⟨hr.1, by linarith [hr.2]⟩]
  rw [hturn, Complex.sub_im, htotal, hw_eq]
  ring

end IsSimpleClosedCurve
