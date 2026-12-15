/-
Copyright (c) 2026 Francesco Bullo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Francesco Bullo
-/
module

public import ControlLib.ODEs.InclusionConvergence
public import ControlLib.ODEs.PicardLindelof
public import Mathlib.MeasureTheory.Function.Floor
public import Architect

/-!
# Existence of solutions of differential inclusions

If the values of `F` are nonempty, closed, convex and bounded by `M` on the closed ball of radius
`r` around `x₀`, and `F` is upper semicontinuous there, then `ẋ ∈ F(x)` has a solution on `[0, T]`
starting at `x₀` whenever `M T ≤ r`.  The Filippov inclusion of a locally essentially bounded
field satisfies these hypotheses, so Filippov solutions exist from every initial state.

## Main results

* `DifferentialInclusion.exists_isSolutionOn_Icc`: local existence for upper semicontinuous
  inclusions with nonempty, closed, convex, bounded values.
* `DifferentialInclusion.exists_isSolutionOn_filippov`: local existence of Filippov solutions for
  a locally essentially bounded field.

## Implementation notes

The solution is the uniform limit of a subsequence of Euler polygons.  The `n`-th polygon has
step `h = 1 / (n + 1)` and on `[k h, (k + 1) h]` moves with a velocity chosen in `F` at its vertex
`p_k`.  It is written as `x₀ + ∫₀ᵗ v`, with `v` the step function of these velocities, so that it
is a solution of the inclusion `ẋ ∈ ⋃ {F(z) : ‖z - x‖ ≤ M h}`.  The polygons are `M`-Lipschitz
with values in the ball, Arzelà–Ascoli gives a uniformly convergent subsequence, and the
convergence theorem for approximate solutions shows that the limit solves `ẋ ∈ F(x)`.  Maximal
solutions are not formalized.
-/

@[expose] public section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal

namespace DifferentialInclusion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {S : DifferentialInclusion E}

/-- **Local existence for differential inclusions**: if on the closed ball of radius `r` around
`x₀` the values of `F` are nonempty, closed, convex and bounded by `M`, and `F` is upper
semicontinuous, then `ẋ ∈ F(x)` has a solution on `[0, T]` with `x(0) = x₀` and values in the
ball, whenever `M T ≤ r`.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
Proposition S2. -/
@[blueprint "thm:differentialInclusion-exists-isSolutionOn-Icc"
  (title := "Local existence for differential inclusions")
  (statement := /-- Let $E$ be a finite-dimensional real normed space, $x_0 \in E$, $r, T \ge 0$
    and $M \ge 0$ with $M T \le r$.  Assume that for every $y$ with $\|y - x_0\| \le r$ the set
    $F(y)$ is nonempty, closed and convex, every $w \in F(y)$ satisfies $\|w\| \le M$, and $F$
    is upper hemicontinuous at $y$.  Then $\dot x \in F(x)$ has a solution $x$ on $[0, T]$
    (\cref{def:differentialInclusion-isSolutionOn}) with $x(0) = x_0$ and
    $\|x(t) - x_0\| \le r$ for $t \in [0, T]$.

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), Proposition~S2. -/)
  (proof := /-- For $h = 1 / (n + 1)$ let $p_0 = x_0$ and $p_{k+1} = p_k + h\, w_k$, with
    $w_k \in F(p_k)$ when $p_k$ lies in the ball, and let $x_n(t) = x_0 + \int_0^t v_n$, where
    $v_n = w_k$ on $[k h, (k + 1) h)$.  Then $x_n(k h) = p_k$, $x_n$ is $M$-Lipschitz and stays in
    the ball on $[0, T]$, and $v_n(t) \in F(p_k)$ with $\|p_k - x_n(t)\| \le M h$: the polygon
    solves $\dot x \in \bigcup_{\|z - x\| \le M h} F(z)$.  By Arzel\`a--Ascoli
    (\cref{lem:exists-subseq-tendstoUniformlyOn-of-lipschitzOnWith}) a subsequence converges
    uniformly on $[0, T]$, and the convergence theorem for approximate solutions
    (\cref{thm:differentialInclusion-isSolutionOn-of-tendstoUniformlyOn-of-forall-subset})
    shows that the limit solves $\dot x \in F(x)$. -/)]
theorem exists_isSolutionOn_Icc {x₀ : E} {r T : ℝ} {M : ℝ≥0} (hT : 0 ≤ T) (hMT : M * T ≤ r)
    (hne : ∀ y ∈ closedBall x₀ r, (S.F y).Nonempty)
    (hM : ∀ y ∈ closedBall x₀ r, ∀ w ∈ S.F y, ‖w‖ ≤ M)
    (husc : ∀ y ∈ closedBall x₀ r, UpperHemicontinuousAt S.F y)
    (hconv : ∀ y ∈ closedBall x₀ r, Convex ℝ (S.F y))
    (hclosed : ∀ y ∈ closedBall x₀ r, IsClosed (S.F y)) :
    ∃ x : ℝ → E, x 0 = x₀ ∧ S.IsSolutionOn x (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, x t ∈ closedBall x₀ r := by
  classical
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  -- a selection of `F` on the ball, `0` elsewhere
  let sel : E → E := fun y =>
    if hy : y ∈ closedBall x₀ r ∧ (S.F y).Nonempty then hy.2.some else 0
  have hsel_norm : ∀ y, ‖sel y‖ ≤ M := by
    intro y
    simp only [sel]
    split_ifs with hy
    · exact hM y hy.1 _ hy.2.some_mem
    · simp
  have hsel_mem : ∀ y ∈ closedBall x₀ r, sel y ∈ S.F y := by
    intro y hy
    simp only [sel]
    split_ifs with h'
    · exact h'.2.some_mem
    · exact absurd ⟨hy, hne y hy⟩ h'
  -- step sizes and vertices of the Euler polygons
  let h : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hh : ∀ n, 0 < h n := fun n => by positivity
  let p : ℕ → ℕ → E := fun n k => Nat.rec x₀ (fun _ pk => pk + h n • sel pk) k
  have hpsucc : ∀ n k, p n (k + 1) = p n k + h n • sel (p n k) := fun _ _ => rfl
  -- the velocity of the `n`-th polygon, and the polygon
  let v : ℕ → ℝ → E := fun n s => sel (p n ⌊s / h n⌋₊)
  have hv_norm : ∀ n s, ‖v n s‖ ≤ M := fun _ _ => hsel_norm _
  have hv_meas : ∀ n, Measurable (v n) := fun n =>
    (measurable_from_nat (f := fun k => sel (p n k))).comp
      ((measurable_id.div_const _).nat_floor)
  have hv_int : ∀ n a b, IntervalIntegrable (v n) volume a b := fun n _ _ =>
    (intervalIntegrable_const (c := (M : ℝ))).mono_fun' (hv_meas n).aestronglyMeasurable
      (Eventually.of_forall fun s => hv_norm n s)
  let xs : ℕ → ℝ → E := fun n t => x₀ + ∫ s in (0 : ℝ)..t, v n s
  have hxs0 : ∀ n, xs n 0 = x₀ := fun n => by simp [xs]
  have hxs_sub : ∀ n a b, xs n b - xs n a = ∫ s in a..b, v n s := fun n a b => by
    simp only [xs]
    rw [add_sub_add_left_eq_sub,
      intervalIntegral.integral_interval_sub_left (hv_int n 0 b) (hv_int n 0 a)]
  have hxs_lip : ∀ n a b, ‖xs n b - xs n a‖ ≤ M * |b - a| := fun n a b => by
    rw [hxs_sub]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun s _ => hv_norm n s
  -- the polygon passes through its vertices
  have hxs_p : ∀ (n k : ℕ), xs n (k * h n) = p n k := by
    intro n k
    induction k with
    | zero => change xs n ((0 : ℕ) * h n) = x₀; simpa using hxs0 n
    | succ k ih =>
      have hstep : ∫ s in (k * h n)..((k + 1 : ℕ) * h n), v n s = h n • sel (p n k) := by
        have hconst : ∫ s in (k * h n)..((k + 1 : ℕ) * h n), v n s =
            ∫ _ in (k * h n)..((k + 1 : ℕ) * h n), sel (p n k) := by
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards [compl_mem_ae_iff.2 (measure_singleton (((k + 1 : ℕ) : ℝ) * h n))]
            with s hs hsI
          have hle : (k : ℝ) * h n ≤ ((k + 1 : ℕ) : ℝ) * h n := by
            push_cast; nlinarith [hh n]
          rw [uIoc_of_le hle] at hsI
          have hlt : s < ((k + 1 : ℕ) : ℝ) * h n := lt_of_le_of_ne hsI.2 hs
          have hs0 : 0 ≤ s / h n := div_nonneg (le_trans (by positivity) hsI.1.le) (hh n).le
          simp only [v]
          congr 2
          rw [Nat.floor_eq_iff hs0]
          constructor
          · rw [le_div_iff₀ (hh n)]; exact hsI.1.le
          · rw [div_lt_iff₀ (hh n)]; push_cast at hlt; linarith
        rw [hconst, intervalIntegral.integral_const]
        congr 1
        push_cast
        ring
      have := hxs_sub n (k * h n) ((k + 1 : ℕ) * h n)
      rw [hstep, ih] at this
      rw [hpsucc, ← this]
      abel
  -- the polygons stay in the ball on `[0, T]`
  have hxs_ball : ∀ n t, 0 ≤ t → t ≤ T → xs n t ∈ closedBall x₀ r := fun n t h0 hT' => by
    rw [mem_closedBall, dist_eq_norm, ← hxs0 n]
    refine (hxs_lip n 0 t).trans ?_
    rw [sub_zero, abs_of_nonneg h0]
    exact (mul_le_mul_of_nonneg_left hT' M.2).trans hMT
  -- the `n`-th polygon solves the inclusion with `F` evaluated within `M h n`
  let Ss : ℕ → DifferentialInclusion E := fun n =>
    ⟨fun y => ⋃ z ∈ closedBall y (M * h n) ∩ closedBall x₀ r, S.F z⟩
  have hsol : ∀ n, (Ss n).IsSolutionOn (xs n) (Icc 0 T) := by
    intro n
    refine ⟨v n, Eventually.of_forall fun t ht => ?_,
      fun a b _ _ => ⟨hv_int n a b, hxs_sub n a b⟩⟩
    have ht0 : 0 ≤ t / h n := div_nonneg ht.1 (hh n).le
    have hk1 : (⌊t / h n⌋₊ : ℝ) * h n ≤ t := (le_div_iff₀ (hh n)).1 (Nat.floor_le ht0)
    have hk2 : t < ((⌊t / h n⌋₊ : ℝ) + 1) * h n := (div_lt_iff₀ (hh n)).1 (Nat.lt_floor_add_one _)
    have hk0 : 0 ≤ (⌊t / h n⌋₊ : ℝ) * h n := by positivity
    have hpk : p n ⌊t / h n⌋₊ ∈ closedBall x₀ r := by
      rw [← hxs_p]; exact hxs_ball n _ hk0 (hk1.trans ht.2)
    refine mem_iUnion₂.2 ⟨p n ⌊t / h n⌋₊, ⟨?_, hpk⟩, hsel_mem _ hpk⟩
    rw [mem_closedBall, dist_eq_norm, ← hxs_p, norm_sub_rev]
    refine (hxs_lip n _ t).trans ?_
    rw [abs_of_nonneg (by linarith)]
    gcongr
    linarith
  -- Arzelà–Ascoli
  have hlipOn : ∀ n, LipschitzOnWith M (xs n) (Icc 0 T) := fun n =>
    LipschitzOnWith.of_dist_le_mul fun a _ b _ => by
      rw [dist_eq_norm, Real.dist_eq]; exact hxs_lip n b a
  obtain ⟨x, ns, hns, hlim⟩ := exists_subseq_tendstoUniformlyOn_of_lipschitzOnWith isCompact_Icc
    (isCompact_closedBall x₀ r) hlipOn (fun n t ht => hxs_ball n t ht.1 ht.2)
  have hxball : ∀ t ∈ Icc 0 T, x t ∈ closedBall x₀ r := fun t ht =>
    isClosed_closedBall.mem_of_tendsto (hlim.tendsto_at ht)
      (Eventually.of_forall fun _ => hxs_ball _ t ht.1 ht.2)
  refine ⟨x, ?_, ?_, hxball⟩
  · refine tendsto_nhds_unique (hlim.tendsto_at ⟨le_rfl, hT⟩) ?_
    simp only [hxs0]
    exact tendsto_const_nhds
  · refine isSolutionOn_of_tendstoUniformlyOn_of_forall_subset (Ss := fun k => Ss (ns k))
      (xs := fun k => xs (ns k)) (M := M) (Eventually.of_forall fun k => hsol (ns k))
      (Eventually.of_forall fun k t _ w hw => ?_) (fun δ hδ => ?_) hlim
      (fun t ht => husc _ (hxball t ht)) (fun t ht => hconv _ (hxball t ht))
      (fun t ht => hclosed _ (hxball t ht))
    · obtain ⟨z, hz, hwz⟩ := mem_iUnion₂.1 hw
      exact hM z hz.2 w hwz
    · have hlim0 : Tendsto (fun k => (M : ℝ) * h (ns k)) atTop (𝓝 0) := by
        simpa [h] using (tendsto_one_div_add_atTop_nhds_zero_nat.comp hns.tendsto_atTop).const_mul
          (M : ℝ)
      filter_upwards [hlim0 (Iio_mem_nhds hδ)] with k hk y w hw
      obtain ⟨z, hz, hwz⟩ := mem_iUnion₂.1 hw
      exact mem_iUnion₂.2 ⟨z, lt_of_le_of_lt (mem_closedBall.1 hz.1) hk, hwz⟩

/-- **Existence of Filippov solutions**: if `X` is locally essentially bounded, then from every
initial state there is a Filippov solution of `ẋ = X(x)` on some interval `[0, T]` with `T > 0`.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
Proposition 3. -/
@[blueprint "thm:differentialInclusion-exists-isSolutionOn-filippov"
  (title := "Existence of Filippov solutions")
  (statement := /-- Let $E$ be a finite-dimensional real normed space with a measure that is
    positive on nonempty open sets, and $X : E \to E$ locally essentially bounded
    (\cref{def:isLocallyEssBounded}).  For every $x_0 \in E$ there are $T > 0$ and a Filippov
    solution $x$ of $\dot x = X(x)$ on $[0, T]$ (\cref{def:differentialInclusion-filippov},
    \cref{def:differentialInclusion-isSolutionOn}) with $x(0) = x_0$.

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), Proposition~3. -/)
  (proof := /-- The Filippov map is locally bounded (\cref{lem:isLocallyBounded-filippovMap}),
    hence bounded by some $M$ on the closed unit ball around $x_0$
    (\cref{lem:isLocallyBounded-isBounded-biUnion-of-isCompact}).  Its values are nonempty
    (\cref{lem:nonempty-filippovMap}), closed and convex, and it is upper hemicontinuous
    (\cref{lem:upperHemicontinuousAt-filippovMap}).  Local existence
    (\cref{thm:differentialInclusion-exists-isSolutionOn-Icc}) with $r = 1$ and
    $T = 1 / (M + 1)$ concludes. -/)]
theorem exists_isSolutionOn_filippov [MeasureSpace E] [(volume : Measure E).IsOpenPosMeasure]
    {X : E → E} (hX : IsLocallyEssBounded X) (x₀ : E) :
    ∃ T > (0 : ℝ), ∃ x : ℝ → E, x 0 = x₀ ∧ (filippov X).IsSolutionOn x (Icc 0 T) := by
  obtain ⟨C, hC⟩ := ((isLocallyBounded_filippovMap hX).isBounded_biUnion_of_isCompact
    (isCompact_closedBall x₀ 1)).exists_norm_le
  set M : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
  have hM : ∀ y ∈ closedBall x₀ 1, ∀ w ∈ (filippov X).F y, ‖w‖ ≤ M := fun y hy w hw =>
    (hC w (mem_iUnion₂.2 ⟨y, hy, hw⟩)).trans (le_max_left _ _)
  have hMpos : (0 : ℝ) < M + 1 := by positivity
  obtain ⟨x, hx0, hx, -⟩ := exists_isSolutionOn_Icc (S := filippov X) (x₀ := x₀) (r := 1)
    (T := 1 / (M + 1)) (M := M) (by positivity)
    (by rw [mul_one_div, div_le_one hMpos]; linarith)
    (fun y _ => nonempty_filippovMap (hX y).choose_spec) hM
    (fun y _ => upperHemicontinuousAt_filippovMap (hX y).choose_spec)
    (fun _ _ => convex_filippovMap) (fun _ _ => isClosed_filippovMap)
  exact ⟨1 / (M + 1), by positivity, x, hx0, hx⟩

end DifferentialInclusion
