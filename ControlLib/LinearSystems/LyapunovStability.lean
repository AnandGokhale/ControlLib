/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas, Anand Gokhale
-/
module

public import ControlLib.LinearSystems.LTVSolutions
public import ControlLib.Analysis.PositiveDefinite
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Architect

/-!
# Lyapunov stability of autonomous systems

Chapter 9 of Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*: stability,
asymptotic and exponential stability of the origin of `ẋ = f(x)` with `f` locally Lipschitz on an
open domain `D`; the stability hierarchy and why it is strict; the derivative along trajectories;
Lyapunov's stability and exponential stability theorems; LaSalle's invariance principle.

George Pappas's statements and proofs, copied from LinearSystems, for the results where
ControlLib's own versions (`Stability/Continuous/`) are weaker: here every stability notion
includes the existence of solutions on `[0, ∞)` inside `D`, so the Lyapunov theorems also give
existence, the hierarchy needs no forward completeness, and LaSalle needs only local Lipschitz
continuity. Solutions are classical solutions inside `D` (`IsODESolutionOn`); ControlLib's
notions use Carathéodory trajectories. See the book-port technical-debt notes.
-/

@[expose] public section

namespace LinearSystems

/-! ## From `Foundations/LinearODE.lean` -/

section S0

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix
variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `l09:lem:gronwall` If `w : [0, ∞) → ℝ` is differentiable with `ẇ(t) ≤ -kw(t)` for all `t ≥ 0`
(`k ∈ ℝ`), then `w(t) ≤ e^{-kt}w(0)` for all `t ≥ 0`.
DECISION: "differentiable on `[0, ∞)`" is a derivative `w'(t)` within `[0, ∞)` at every `t ≥ 0`
(one-sided at `0`). -/
theorem le_exp_mul_of_deriv_le_neg_mul (w w' : ℝ → ℝ) (k : ℝ)
    (hw : ∀ t, 0 ≤ t → HasDerivWithinAt w (w' t) (Set.Ici 0) t)
    (hk : ∀ t, 0 ≤ t → w' t ≤ -k * w t) :
    ∀ t, 0 ≤ t → w t ≤ Real.exp (-k * t) * w 0 := by
  intro t ht
  set g : ℝ → ℝ := fun s => w s * Real.exp (k * s)
  have hg : ∀ s, 0 ≤ s → HasDerivWithinAt g (w' s * Real.exp (k * s) +
      w s * (Real.exp (k * s) * k)) (Set.Ici 0) s := fun s hs =>
    (hw s hs).mul ((Real.hasDerivAt_exp (k * s)).comp s
      ((hasDerivAt_id s).const_mul k) |>.hasDerivWithinAt |>.congr_deriv (by simp))
  have hanti : AntitoneOn g (Set.Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun s => w' s * Real.exp (k * s) +
      w s * (Real.exp (k * s) * k)) (convex_Ici 0)
      (fun s hs => (hg s hs).continuousWithinAt) (fun s hs => ?_) (fun s hs => ?_)
    · rw [interior_Ici] at hs ⊢
      exact (hg s (le_of_lt hs)).mono Set.Ioi_subset_Ici_self
    · rw [interior_Ici] at hs
      have := hk s hs.le
      have he := Real.exp_pos (k * s)
      nlinarith
  have h := hanti (Set.self_mem_Ici) ht ht
  simp only [g, mul_zero, Real.exp_zero, mul_one] at h
  have he := Real.exp_pos (k * t)
  rw [show Real.exp (-k * t) = (Real.exp (k * t))⁻¹ by rw [← Real.exp_neg]; ring_nf]
  rw [inv_mul_eq_div, le_div_iff₀ he]
  exact h

end S0

/-! ## From `Foundations/ODEContinuation.lean` -/

section S1

open Set Metric Filter Topology
open scoped NNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Picard–Lindelöf with the solution confined to the ball on which the hypotheses hold: if
`‖f‖ ≤ L` and `f` is `K`-Lipschitz on `closedBall p a`, and `L ε ≤ a`, then `ẋ = f(x)`,
`x(t₀) = p` has a solution on `[t₀, t₀ + ε]` with values in `closedBall p a`. -/
theorem exists_solution_Icc_mem_closedBall [CompleteSpace E] {f : E → E} {p : E}
    {a L K : ℝ≥0} (hb : ∀ x ∈ closedBall p a, ‖f x‖ ≤ L)
    (hl : LipschitzOnWith K f (closedBall p a)) {t₀ ε : ℝ} (hε : 0 ≤ ε)
    (hm : (L : ℝ) * ε ≤ a) :
    ∃ y : ℝ → E, y t₀ = p ∧ ∀ t ∈ Icc t₀ (t₀ + ε),
      y t ∈ closedBall p a ∧ HasDerivWithinAt y (f (y t)) (Icc t₀ (t₀ + ε)) t := by
  set t0 : Icc t₀ (t₀ + ε) := ⟨t₀, left_mem_Icc.2 (by linarith)⟩
  have hpl : IsPicardLindelof (fun _ => f) t0 p a 0 L K :=
    IsPicardLindelof.of_time_independent hb hl (by simpa [t0, max_eq_left hε] using hm)
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hpl (mem_closedBall_self le_rfl)
  refine ⟨α.compProj, ?_, fun t ht => ⟨α.compProj_mem_closedBall hpl.mul_max_le, ?_⟩⟩
  · rw [ODE.FunSpace.compProj_of_mem t0.2]
    exact ODE.FunSpace.apply_of_zero α
  · apply ODE.hasDerivWithinAt_picard_Icc t0.2 hpl.continuousOn_uncurry
      α.continuous_compProj.continuousOn
      (fun _ _ => α.compProj_mem_closedBall hpl.mul_max_le) p ht |>.congr_of_mem _ ht
    intro t' ht'
    nth_rw 1 [← hα]
    rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]

/-- Uniform local existence over a compact set: for `f` locally Lipschitz on the open `D` and
`K ⊆ D` compact, there is `ε > 0` such that from every `p ∈ K`, at every initial time `t₀`,
`ẋ = f(x)` has a solution on `[t₀, t₀ + ε]` inside `D`. -/
theorem exists_forall_mem_exists_solution_Icc [ProperSpace E] {f : E → E} {D K : Set E}
    (hD : IsOpen D) (hf : LocallyLipschitzOn D f) (hK : IsCompact K) (hKD : K ⊆ D) :
    ∃ ε > (0 : ℝ), ∀ p ∈ K, ∀ t₀ : ℝ, ∃ y : ℝ → E, y t₀ = p ∧ ∀ t ∈ Icc t₀ (t₀ + ε),
      y t ∈ D ∧ HasDerivWithinAt y (f (y t)) (Icc t₀ (t₀ + ε)) t := by
  obtain ⟨δ, hδ, hδD⟩ := hK.exists_cthickening_subset_open hD hKD
  have hC : IsCompact (cthickening δ K) :=
    isCompact_of_isClosed_isBounded isClosed_cthickening hK.isBounded.cthickening
  obtain ⟨Lip, hLip⟩ := (hf.mono hδD).exists_lipschitzOnWith_of_compact hC
  obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn (hf.mono hδD).continuousOn
  set L : ℝ≥0 := ⟨max M 0, le_max_right _ _⟩
  set a : ℝ≥0 := ⟨δ, hδ.le⟩
  have hL : (0 : ℝ) ≤ L := L.2
  refine ⟨δ / (L + 1), by positivity, fun p hp t₀ => ?_⟩
  have hball : closedBall p a ⊆ cthickening δ K := closedBall_subset_cthickening hp δ
  obtain ⟨y, hy0, hy⟩ := exists_solution_Icc_mem_closedBall (f := f) (p := p) (a := a) (L := L)
    (fun x hx => (hM x (hball hx)).trans (le_max_left _ _)) (hLip.mono hball) (t₀ := t₀)
    (ε := δ / (L + 1)) (by positivity) (by
      change (L : ℝ) * (δ / (L + 1)) ≤ δ
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith)
  exact ⟨y, hy0, fun t ht => ⟨hδD (hball (hy t ht).1), (hy t ht).2⟩⟩

/-- Uniqueness on `[a, b]`: two solutions of `ẋ = f(x)` inside `D` on `[a, b]`, with `f` locally
Lipschitz on `D`, that agree at `a` agree on `[a, b]`. -/
theorem eqOn_Icc_of_locallyLipschitzOn {f : E → E} {D : Set E} (hf : LocallyLipschitzOn D f)
    {a b : ℝ} {x y : ℝ → E}
    (hx : ∀ t ∈ Icc a b, x t ∈ D ∧ HasDerivWithinAt x (f (x t)) (Icc a b) t)
    (hy : ∀ t ∈ Icc a b, y t ∈ D ∧ HasDerivWithinAt y (f (y t)) (Icc a b) t)
    (h0 : x a = y a) : EqOn x y (Icc a b) := by
  have hxc : ContinuousOn x (Icc a b) := fun s hs => (hx s hs).2.continuousWithinAt
  have hyc : ContinuousOn y (Icc a b) := fun s hs => (hy s hs).2.continuousWithinAt
  set K := x '' Icc a b ∪ y '' Icc a b
  have hK : IsCompact K := (isCompact_Icc.image_of_continuousOn hxc).union
    (isCompact_Icc.image_of_continuousOn hyc)
  have hKD : K ⊆ D := by
    rintro _ (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    · exact (hx s hs).1
    · exact (hy s hs).1
  obtain ⟨C, hC⟩ := (hf.mono hKD).exists_lipschitzOnWith_of_compact hK
  have hnhds : ∀ s ∈ Ico a b, Icc a b ∈ 𝓝[≥] s := fun s hs =>
    mem_nhdsWithin.2 ⟨Iio b, isOpen_Iio, hs.2, fun u hu => ⟨hs.1.trans hu.2, hu.1.le⟩⟩
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => f) (s := fun _ => K)
    (fun _ _ => hC) hxc
    (fun s hs => (hx s (Ico_subset_Icc_self hs)).2.mono_of_mem_nhdsWithin (hnhds s hs))
    (fun s hs => Or.inl ⟨s, Ico_subset_Icc_self hs, rfl⟩) hyc
    (fun s hs => (hy s (Ico_subset_Icc_self hs)).2.mono_of_mem_nhdsWithin (hnhds s hs))
    (fun s hs => Or.inr ⟨s, Ico_subset_Icc_self hs, rfl⟩) h0

/-- A solution on `[a, b]` restricts to a solution on `[a', b'] ⊆ [a, b]`. -/
theorem solution_Icc_mono {f : E → E} {D : Set E} {a b a' b' : ℝ} {x : ℝ → E}
    (hx : ∀ t ∈ Icc a b, x t ∈ D ∧ HasDerivWithinAt x (f (x t)) (Icc a b) t)
    (h : Icc a' b' ⊆ Icc a b) :
    ∀ t ∈ Icc a' b', x t ∈ D ∧ HasDerivWithinAt x (f (x t)) (Icc a' b') t :=
  fun t ht => ⟨(hx t (h ht)).1, (hx t (h ht)).2.mono h⟩

/-- Gluing a solution on `[0, T]` with a solution on `[T, T + ε]` that starts where the first one
ends gives a solution on `[0, T + ε]`. -/
theorem solution_Icc_glue {f : E → E} {D : Set E} {T ε : ℝ} (hT : 0 ≤ T) (hε : 0 ≤ ε)
    {x y : ℝ → E}
    (hx : ∀ t ∈ Icc 0 T, x t ∈ D ∧ HasDerivWithinAt x (f (x t)) (Icc 0 T) t)
    (hy : ∀ t ∈ Icc T (T + ε), y t ∈ D ∧ HasDerivWithinAt y (f (y t)) (Icc T (T + ε)) t)
    (hxy : y T = x T) :
    ∀ t ∈ Icc 0 (T + ε), (fun s => if s ≤ T then x s else y s) t ∈ D ∧
      HasDerivWithinAt (fun s => if s ≤ T then x s else y s)
        (f ((fun s => if s ≤ T then x s else y s) t)) (Icc 0 (T + ε)) t := by
  set z : ℝ → E := fun s => if s ≤ T then x s else y s
  have hzx : ∀ s ∈ Icc 0 T, z s = x s := fun s hs => by simp [z, hs.2]
  have hzy : ∀ s ∈ Icc T (T + ε), z s = y s := fun s hs => by
    by_cases h : s ≤ T
    · have : s = T := le_antisymm h hs.1
      subst this
      simp [z, hxy]
    · simp [z, h]
  have hunion : Icc 0 (T + ε) = Icc 0 T ∪ Icc T (T + ε) :=
    (Icc_union_Icc_eq_Icc hT (by linarith)).symm
  intro t ht
  rcases lt_trichotomy t T with htT | rfl | htT
  · have ht' : t ∈ Icc 0 T := ⟨ht.1, htT.le⟩
    refine ⟨by rw [hzx t ht']; exact (hx t ht').1, ?_⟩
    rw [hzx t ht']
    refine ((hx t ht').2.congr hzx (hzx t ht')).mono_of_mem_nhdsWithin ?_
    exact mem_nhdsWithin.2 ⟨Iio T, isOpen_Iio, htT, fun u hu => ⟨hu.2.1, hu.1.le⟩⟩
  · have ht' : t ∈ Icc 0 t := ⟨ht.1, le_rfl⟩
    have ht'' : t ∈ Icc t (t + ε) := ⟨le_rfl, by linarith⟩
    refine ⟨by rw [hzx t ht']; exact (hx t ht').1, ?_⟩
    rw [hunion]
    have h1 := (hx t ht').2.congr hzx (hzx t ht')
    have h2 := (hy t ht'').2.congr hzy (hzy t ht'')
    rw [← hzx t ht'] at h1
    rw [← hzy t ht''] at h2
    exact h1.union h2
  · have ht' : t ∈ Icc T (T + ε) := ⟨htT.le, ht.2⟩
    refine ⟨by rw [hzy t ht']; exact (hy t ht').1, ?_⟩
    rw [hzy t ht']
    refine ((hy t ht').2.congr hzy (hzy t ht')).mono_of_mem_nhdsWithin ?_
    exact mem_nhdsWithin.2 ⟨Ioi T, isOpen_Ioi, htT, fun u hu => ⟨hu.1.le, hu.2.2⟩⟩

/-- **Continuation of solutions confined to a compact set.** Let `f` be locally Lipschitz on the
open `D` and `K ⊆ D` compact, `x₀ ∈ K`, and suppose the a-priori bound: every solution of
`ẋ = f(x)`, `x(0) = x₀` inside `D` on any `[0, T]` stays in `K`. Then a solution exists on
`[0, ∞)`, with values in `K`. (It is unique: `eqOn_Ici_of_locallyLipschitzOn`.) -/
theorem exists_solution_Ici_of_forall_mem_compact [ProperSpace E] {f : E → E} {D K : Set E}
    (hD : IsOpen D) (hf : LocallyLipschitzOn D f) (hK : IsCompact K) (hKD : K ⊆ D) {x₀ : E}
    (hx₀ : x₀ ∈ K)
    (hconf : ∀ T, 0 ≤ T → ∀ x : ℝ → E, x 0 = x₀ →
      (∀ t ∈ Icc 0 T, x t ∈ D ∧ HasDerivWithinAt x (f (x t)) (Icc 0 T) t) →
      ∀ t ∈ Icc 0 T, x t ∈ K) :
    ∃ x : ℝ → E, x 0 = x₀ ∧
      ∀ t ∈ Ici (0 : ℝ), x t ∈ K ∧ HasDerivWithinAt x (f (x t)) (Ici 0) t := by
  obtain ⟨ε, hε, hloc⟩ := exists_forall_mem_exists_solution_Icc hD hf hK hKD
  -- solutions on `[0, (k + 1) ε]` for every `k`
  have hstep : ∀ k : ℕ, ∃ x : ℝ → E, x 0 = x₀ ∧ ∀ t ∈ Icc 0 ((k + 1) * ε),
      x t ∈ D ∧ HasDerivWithinAt x (f (x t)) (Icc 0 ((k + 1) * ε)) t := by
    intro k
    induction k with
    | zero =>
      obtain ⟨y, hy0, hy⟩ := hloc x₀ hx₀ 0
      exact ⟨y, hy0, by simpa using hy⟩
    | succ k ih =>
      obtain ⟨x, hx0, hx⟩ := ih
      have hT : (0 : ℝ) ≤ (k + 1) * ε := by positivity
      have hxK : x ((k + 1) * ε) ∈ K := hconf _ hT x hx0 hx _ ⟨hT, le_rfl⟩
      obtain ⟨y, hy0, hy⟩ := hloc _ hxK ((k + 1) * ε)
      refine ⟨fun s => if s ≤ (k + 1) * ε then x s else y s, by simp [hT, hx0], ?_⟩
      have hk : ((k + 1 : ℕ) + 1 : ℝ) * ε = (k + 1) * ε + ε := by push_cast; ring
      rw [hk]
      exact solution_Icc_glue hT hε.le hx hy hy0
  -- hence on every `[0, T]`
  have hall : ∀ T : ℝ, 0 ≤ T → ∃ x : ℝ → E, x 0 = x₀ ∧ ∀ t ∈ Icc 0 T,
      x t ∈ D ∧ HasDerivWithinAt x (f (x t)) (Icc 0 T) t := by
    intro T hT
    obtain ⟨k, hk⟩ := exists_nat_gt (T / ε)
    obtain ⟨x, hx0, hx⟩ := hstep k
    refine ⟨x, hx0, solution_Icc_mono hx (Icc_subset_Icc le_rfl ?_)⟩
    have := (div_lt_iff₀ hε).1 hk
    nlinarith
  choose! sol hsol0 hsol using hall
  -- any two of them agree where both are defined
  have hagree : ∀ T₁ T₂ : ℝ, 0 ≤ T₁ → 0 ≤ T₂ → ∀ t ∈ Icc 0 (min T₁ T₂), sol T₁ t = sol T₂ t := by
    intro T₁ T₂ h₁ h₂
    exact eqOn_Icc_of_locallyLipschitzOn hf
      (solution_Icc_mono (hsol T₁ h₁) (Icc_subset_Icc le_rfl (min_le_left _ _)))
      (solution_Icc_mono (hsol T₂ h₂) (Icc_subset_Icc le_rfl (min_le_right _ _)))
      ((hsol0 T₁ h₁).trans (hsol0 T₂ h₂).symm)
  set z : ℝ → E := fun t => sol (t + 1) t
  have hz : ∀ T, 0 ≤ T → ∀ s ∈ Icc 0 T, z s = sol T s := fun T hT s hs =>
    hagree (s + 1) T (by linarith [hs.1]) hT s ⟨hs.1, le_min (by linarith) hs.2⟩
  refine ⟨z, ?_, fun t ht => ?_⟩
  · rw [hz 1 zero_le_one 0 ⟨le_rfl, zero_le_one⟩, hsol0 1 zero_le_one]
  have ht1 : (0 : ℝ) ≤ t + 1 := by linarith [mem_Ici.1 ht]
  have htm : t ∈ Icc 0 (t + 1) := ⟨ht, by linarith⟩
  have hD' := hsol (t + 1) ht1 t htm
  refine ⟨?_, ?_⟩
  · rw [hz (t + 1) ht1 t htm]
    exact hconf (t + 1) ht1 _ (hsol0 _ ht1) (hsol _ ht1) t htm
  · rw [hz (t + 1) ht1 t htm]
    refine (hD'.2.congr (hz (t + 1) ht1) (hz (t + 1) ht1 t htm)).mono_of_mem_nhdsWithin ?_
    exact mem_nhdsWithin.2 ⟨Iio (t + 1), isOpen_Iio, by simp,
      fun u hu => ⟨hu.2, hu.1.le⟩⟩

/-- Along a solution inside the open `D` on `[a, b]`, a function `V` differentiable on `D` with
`V'(x) f(x) ≤ 0` on `D` is nonincreasing. -/
theorem antitoneOn_comp_solution_Icc {f : E → E} {D : Set E} {V : E → ℝ} (hD : IsOpen D)
    (hV : DifferentiableOn ℝ V D) (hVdot : ∀ x ∈ D, fderiv ℝ V x (f x) ≤ 0) {a b : ℝ}
    {x : ℝ → E} (hx : ∀ t ∈ Icc a b, x t ∈ D ∧ HasDerivWithinAt x (f (x t)) (Icc a b) t) :
    AntitoneOn (fun t => V (x t)) (Icc a b) := by
  have hd : ∀ t ∈ Icc a b, HasDerivWithinAt (fun s => V (x s))
      (fderiv ℝ V (x t) (f (x t))) (Icc a b) t := fun t ht =>
    ((hV.differentiableAt (hD.mem_nhds (hx t ht).1)).hasFDerivAt).comp_hasDerivWithinAt t
      (hx t ht).2
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => fderiv ℝ V (x t) (f (x t)))
    (convex_Icc a b)
    (fun t ht => (hd t ht).continuousWithinAt) (fun t ht => ?_) (fun t ht => ?_)
  · exact (hd t (interior_subset ht)).mono interior_subset
  · exact hVdot _ (hx t (interior_subset ht)).1

/-- **Existence from a compact sublevel set.** Let `f` be locally Lipschitz on the open `D` and
`V` differentiable on `D` with `V'(x) f(x) ≤ 0` on `D`, and suppose `S = {x ∈ D | V x ≤ c}` is
compact. Then from every `x₀ ∈ S` a solution of `ẋ = f(x)` exists on `[0, ∞)`, and every solution
inside `D` on `[0, ∞)` from `x₀` stays in `S` (so `S` is positively invariant). -/
theorem exists_solution_Ici_of_isCompact_sublevel [ProperSpace E] {f : E → E} {D : Set E}
    {V : E → ℝ} {c : ℝ} (hD : IsOpen D) (hf : LocallyLipschitzOn D f)
    (hV : DifferentiableOn ℝ V D) (hVdot : ∀ x ∈ D, fderiv ℝ V x (f x) ≤ 0)
    (hS : IsCompact {x ∈ D | V x ≤ c}) {x₀ : E} (hx₀ : x₀ ∈ D) (hc : V x₀ ≤ c) :
    (∃ x : ℝ → E, x 0 = x₀ ∧
      ∀ t ∈ Ici (0 : ℝ), x t ∈ D ∧ HasDerivWithinAt x (f (x t)) (Ici 0) t) ∧
    ∀ x : ℝ → E, x 0 = x₀ →
      (∀ t ∈ Ici (0 : ℝ), x t ∈ D ∧ HasDerivWithinAt x (f (x t)) (Ici 0) t) →
      ∀ t ∈ Ici (0 : ℝ), x t ∈ D ∧ V (x t) ≤ c := by
  have hconf : ∀ T, 0 ≤ T → ∀ x : ℝ → E, x 0 = x₀ →
      (∀ t ∈ Icc 0 T, x t ∈ D ∧ HasDerivWithinAt x (f (x t)) (Icc 0 T) t) →
      ∀ t ∈ Icc 0 T, x t ∈ {x ∈ D | V x ≤ c} := by
    intro T hT x hx0 hx t ht
    refine ⟨(hx t ht).1, ?_⟩
    have := antitoneOn_comp_solution_Icc hD hV hVdot hx ⟨le_rfl, hT⟩ ht ht.1
    simp only [hx0] at this
    linarith
  refine ⟨?_, fun x hx0 hx t ht => ?_⟩
  · obtain ⟨x, hx0, hx⟩ := exists_solution_Ici_of_forall_mem_compact hD hf hS
      (fun _ h => h.1) ⟨hx₀, hc⟩ hconf
    exact ⟨x, hx0, fun t ht => ⟨(hx t ht).1.1, (hx t ht).2⟩⟩
  · exact hconf t ht x hx0
      (fun s hs => ⟨(hx s hs.1).1, (hx s hs.1).2.mono Icc_subset_Ici_self⟩) t ⟨ht, le_rfl⟩

end S1

/-! ## From `Model/Linearization.lean` -/

section S2

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix
variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Dictionary entry `IsODESolutionOn` (book l09:standing:169 and §9.2 ("we write `x(t)` for the
solution with `x(0) = x₀`"), l09:def:invariant; module `Model/Linearization`): `x` solves the
autonomous equation `ẋ = f(x)` on the set of times `I` (an interval in use) without leaving the
domain `D` of `f`: for every `t ∈ I`, `x(t) ∈ D` and `x` has derivative `f(x(t))` within `I` at `t`
(one-sided at an endpoint of `I`, two-sided inside). Values of `x` outside `I` and of `f` outside
`D` play no role. A forward solution is the case `I = [0, ∞)`; a solution "for all `t ≤ 0`" is
`I = (-∞, 0]`. For `D = I = ℝ` it is the Ch. 5 `IsTrajectory` of the input-free system:
`IsTrajectory` asks for a two-sided derivative at every real `t`, which a solution of `ẋ = -x³` from
`x₀ ≠ 0` does not have, hence the time set `I` and the domain `D`. -/
@[blueprint "def:isODESolutionOn"
  (title := "Solution of an autonomous equation within a domain")
  (statement := /-- Let $f : \mathbb{R}^n \to \mathbb{R}^n$, $D \subseteq \mathbb{R}^n$ and
    $I \subseteq \mathbb{R}$. A function $x : \mathbb{R} \to \mathbb{R}^n$ is a \emph{solution of}
    $\dot x = f(x)$ \emph{on $I$ in $D$} if, for every $t \in I$, $x(t) \in D$ and $x$ has
    derivative $f(x(t))$ at $t$ within $I$ (one-sided at an endpoint of $I$).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Section~9.1.
  -/)]
def IsODESolutionOn (f : (Fin n → ℝ) → Fin n → ℝ) (D : Set (Fin n → ℝ)) (I : Set ℝ)
    (x : ℝ → Fin n → ℝ) : Prop :=
  ∀ t ∈ I, x t ∈ D ∧ HasDerivWithinAt x (f (x t)) I t

/-- Helper (no book label, l09:standing:169): solutions of `ẋ = f(x)` on `[0, ∞)` inside `D` are
unique when `f` is locally Lipschitz on `D`. -/
theorem IsODESolutionOn.eq_of_locallyLipschitzOn {f : (Fin n → ℝ) → Fin n → ℝ}
    {D : Set (Fin n → ℝ)} {x y : ℝ → Fin n → ℝ} (hf : LocallyLipschitzOn D f)
    (hx : IsODESolutionOn f D (Set.Ici 0) x) (hy : IsODESolutionOn f D (Set.Ici 0) y)
    (h0 : x 0 = y 0) : ∀ t, 0 ≤ t → x t = y t := by
  intro T hT
  have hxc : ContinuousOn x (Set.Icc 0 T) := fun s hs =>
    ((hx s hs.1).2.continuousWithinAt).mono Set.Icc_subset_Ici_self
  have hyc : ContinuousOn y (Set.Icc 0 T) := fun s hs =>
    ((hy s hs.1).2.continuousWithinAt).mono Set.Icc_subset_Ici_self
  set K := x '' Set.Icc 0 T ∪ y '' Set.Icc 0 T
  have hK : IsCompact K := (isCompact_Icc.image_of_continuousOn hxc).union
    (isCompact_Icc.image_of_continuousOn hyc)
  have hKD : K ⊆ D := by
    rintro _ (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    · exact (hx s hs.1).1
    · exact (hy s hs.1).1
  obtain ⟨C, hC⟩ := (hf.mono hKD).exists_lipschitzOnWith_of_compact hK
  have h := ODE_solution_unique_of_mem_Icc_right (v := fun _ => f) (s := fun _ => K)
    (fun _ _ => hC) hxc
    (fun s hs => (hx s hs.1).2.mono (Set.Ici_subset_Ici.2 hs.1))
    (fun s hs => Or.inl ⟨s, Set.Ico_subset_Icc_self hs, rfl⟩) hyc
    (fun s hs => (hy s hs.1).2.mono (Set.Ici_subset_Ici.2 hs.1))
    (fun s hs => Or.inr ⟨s, Set.Ico_subset_Icc_self hs, rfl⟩) h0
  exact h ⟨hT, le_rfl⟩

end S2

/-! ## From `Stability/LyapunovSolutions.lean` -/

section S3

open Set Metric Filter Topology Matrix
variable {n : ℕ}

/-- Helper (no book label, l09:thm:dt): a coordinate is bounded by the Euclidean norm. -/
lemma abs_apply_le_sqrt_dotProduct (x : Fin n → ℝ) (i : Fin n) : |x i| ≤ Real.sqrt (x ⬝ᵥ x) :=
  Real.abs_le_sqrt (by
    rw [dotProduct, sq]
    exact Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg (x j))
      (Finset.mem_univ i))

/-- Helper (no book label, l09:thm:dt): the sup norm is bounded by the Euclidean norm. -/
lemma norm_le_sqrt_dotProduct (x : Fin n → ℝ) : ‖x‖ ≤ Real.sqrt (x ⬝ᵥ x) :=
  (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => by
    rw [Real.norm_eq_abs]; exact abs_apply_le_sqrt_dotProduct x i

/-- Helper (no book label, l09:thm:dt): the Euclidean norm is continuous. -/
lemma continuous_sqrt_dotProduct : Continuous fun x : Fin n → ℝ => Real.sqrt (x ⬝ᵥ x) := by
  simp only [dotProduct]
  fun_prop

/-- Helper (no book label, l09:thm:dt): closed Euclidean balls are compact. -/
lemma isCompact_sqrt_dotProduct_le (r : ℝ) :
    IsCompact {x : Fin n → ℝ | Real.sqrt (x ⬝ᵥ x) ≤ r} := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_le continuous_sqrt_dotProduct continuous_const) ?_
  rw [isBounded_iff_forall_norm_le]
  exact ⟨r, fun x hx => (norm_le_sqrt_dotProduct x).trans hx⟩

/-- Helper (no book label, l09:thm:dt): a function continuous and positive on a compact set has a
positive lower bound there. -/
lemma exists_pos_le_of_isCompact {K : Set (Fin n → ℝ)} {g : (Fin n → ℝ) → ℝ} (hK : IsCompact K)
    (hg : ContinuousOn g K) (hpos : ∀ x ∈ K, 0 < g x) : ∃ α > 0, ∀ x ∈ K, α ≤ g x := by
  rcases K.eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, by simp [h]⟩
  · obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn h hg
    exact ⟨g y, hpos y hy, fun x hx => hmin hx⟩

/-- Along every solution on `[0, ∞)` inside the open `D`, a function `V` differentiable on `D` with
`V'(x) f(x) ≤ 0` on `D` is nonincreasing. -/
theorem antitoneOn_comp_of_isODESolutionOn {f : (Fin n → ℝ) → Fin n → ℝ} {D : Set (Fin n → ℝ)}
    {V : (Fin n → ℝ) → ℝ} (hD : IsOpen D) (hV : DifferentiableOn ℝ V D)
    (hVdot : ∀ x ∈ D, fderiv ℝ V x (f x) ≤ 0) {x : ℝ → Fin n → ℝ}
    (hx : IsODESolutionOn f D (Ici 0) x) : AntitoneOn (fun t => V (x t)) (Ici 0) :=
  fun _ hs t ht hst =>
    antitoneOn_comp_solution_Icc hD hV hVdot (a := 0) (b := t)
      (fun u hu => ⟨(hx u hu.1).1, (hx u hu.1).2.mono Icc_subset_Ici_self⟩)
      ⟨hs, hst⟩ ⟨ht, le_rfl⟩ hst

/-- The derivative of `t ↦ V(x(t))` along a solution is `V'(x(t)) f(x(t))`. -/
theorem hasDerivWithinAt_comp_of_isODESolutionOn {f : (Fin n → ℝ) → Fin n → ℝ}
    {D : Set (Fin n → ℝ)} {V : (Fin n → ℝ) → ℝ} (hD : IsOpen D) (hV : DifferentiableOn ℝ V D)
    {I : Set ℝ} {x : ℝ → Fin n → ℝ} (hx : IsODESolutionOn f D I x) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (fun s => V (x s)) (fderiv ℝ V (x t) (f (x t))) I t :=
  ((hV.differentiableAt (hD.mem_nhds (hx t ht).1)).hasFDerivAt).comp_hasDerivWithinAt t
    (hx t ht).2

/-- Existence from a compact sublevel set (`exists_solution_Ici_of_isCompact_sublevel`), stated
for `IsODESolutionOn`. -/
theorem exists_isODESolutionOn_of_isCompact_sublevel {f : (Fin n → ℝ) → Fin n → ℝ}
    {D : Set (Fin n → ℝ)} {V : (Fin n → ℝ) → ℝ} {c : ℝ} (hD : IsOpen D)
    (hf : LocallyLipschitzOn D f) (hV : DifferentiableOn ℝ V D)
    (hVdot : ∀ x ∈ D, fderiv ℝ V x (f x) ≤ 0) (hS : IsCompact {x ∈ D | V x ≤ c})
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ D) (hc : V x₀ ≤ c) :
    ∃ x, IsODESolutionOn f D (Ici 0) x ∧ x 0 = x₀ := by
  obtain ⟨x, hx0, hx⟩ := (exists_solution_Ici_of_isCompact_sublevel hD hf hV hVdot hS hx₀ hc).1
  exact ⟨x, hx, hx0⟩

/-- The local trap. Under the hypotheses of Lyapunov's theorem, for every `ε > 0` there are
`0 < δ ≤ r ≤ ε` and a compact `Ω ⊆ D` inside the Euclidean ball of radius `r`, containing the
Euclidean ball of radius `δ`, such that from every point of `Ω` a solution exists on `[0, ∞)` and
every solution from a point of `Ω` stays in `Ω`. (`Ω = {‖x‖₂ ≤ r, V x ≤ β}`, `β` below the minimum
of `V` on the sphere `‖x‖₂ = r`.) -/
theorem exists_lyapunov_trap {f : (Fin n → ℝ) → Fin n → ℝ} {D : Set (Fin n → ℝ)}
    {V : (Fin n → ℝ) → ℝ} (hD : IsOpen D) (h0 : (0 : Fin n → ℝ) ∈ D)
    (hf : LocallyLipschitzOn D f) (hV : ContDiffOn ℝ 1 V D) (hV0 : V 0 = 0)
    (hVpos : ∀ x ∈ D, x ≠ 0 → 0 < V x) (hVdot : ∀ x ∈ D, fderiv ℝ V x (f x) ≤ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r δ : ℝ, 0 < δ ∧ δ ≤ r ∧ r ≤ ε ∧ ∃ Ω : Set (Fin n → ℝ), IsCompact Ω ∧ Ω ⊆ D ∧
      (∀ x ∈ Ω, Real.sqrt (x ⬝ᵥ x) < r) ∧
      (∀ x₀ : Fin n → ℝ, Real.sqrt (x₀ ⬝ᵥ x₀) < δ → x₀ ∈ Ω) ∧
      ∀ x₀ ∈ Ω, (∃ x, IsODESolutionOn f D (Ici 0) x ∧ x 0 = x₀) ∧
        ∀ x, IsODESolutionOn f D (Ici 0) x → x 0 = x₀ → ∀ t, 0 ≤ t → x t ∈ Ω := by
  set e : (Fin n → ℝ) → ℝ := fun x => Real.sqrt (x ⬝ᵥ x)
  have he : Continuous e := continuous_sqrt_dotProduct
  have hVd : DifferentiableOn ℝ V D := hV.differentiableOn one_ne_zero
  have hVc : ContinuousOn V D := hV.continuousOn
  obtain ⟨ρ, hρ, hρD⟩ := Metric.isOpen_iff.1 hD 0 h0
  set r := min ε (ρ / 2)
  have hr : 0 < r := lt_min hε (by positivity)
  have hBD : {x | e x ≤ r} ⊆ D := fun x hx => hρD (by
    rw [mem_ball, dist_zero_right]
    exact ((norm_le_sqrt_dotProduct x).trans hx).trans_lt
      ((min_le_right _ _).trans_lt (by linarith)))
  have hB : IsCompact {x | e x ≤ r} := isCompact_sqrt_dotProduct_le r
  -- `V` is bounded below by `2β > 0` on the sphere `e x = r`
  have hS : IsCompact {x | e x = r} :=
    hB.of_isClosed_subset (isClosed_eq he continuous_const) fun x hx => le_of_eq hx
  obtain ⟨m, hm, hmS⟩ := exists_pos_le_of_isCompact hS
    (hVc.mono fun x hx => hBD (le_of_eq hx)) fun x hx => hVpos x (hBD (le_of_eq hx)) (by
      rintro rfl
      simp [e] at hx
      linarith)
  set β := m / 2
  have hβ : 0 < β := by positivity
  have hβS : ∀ x, e x = r → β < V x := fun x hx => by
    have := hmS x hx
    change m / 2 < V x
    linarith
  -- `V < β` near the origin
  obtain ⟨δ', hδ', hδ'V⟩ := Metric.continuousAt_iff.1
    (hVc.continuousAt (hD.mem_nhds h0)) β hβ
  set δ := min δ' r
  set Ω := {x | e x ≤ r} ∩ V ⁻¹' Iic β
  have hΩsub : Ω ⊆ {x | e x < r} := fun x hx =>
    lt_of_le_of_ne hx.1 fun h => absurd (hβS x h) (not_lt.2 hx.2)
  have hΩD : Ω ⊆ D := fun x hx => hBD hx.1
  have hΩc : IsCompact Ω :=
    hB.of_isClosed_subset ((hVc.mono hBD).preimage_isClosed_of_isClosed
      (isClosed_le he continuous_const) isClosed_Iic) inter_subset_left
  -- every solution from `Ω` stays in `Ω`
  have hstay : ∀ x₀ ∈ Ω, ∀ x, IsODESolutionOn f D (Ici 0) x → x 0 = x₀ →
      ∀ t, 0 ≤ t → x t ∈ Ω := by
    intro x₀ hx₀ x hx hx0 t ht
    have hVle : ∀ s, 0 ≤ s → V (x s) ≤ β := fun s hs => by
      have := antitoneOn_comp_of_isODESolutionOn hD hVd hVdot hx (mem_Ici.2 le_rfl)
        (mem_Ici.2 hs) hs
      simp only [hx0] at this
      exact this.trans hx₀.2
    refine ⟨show e (x t) ≤ r from ?_, hVle t ht⟩
    by_contra hlt
    replace hlt : r < e (x t) := lt_of_not_ge hlt
    have hxc : ContinuousOn (fun s => e (x s)) (Icc 0 t) :=
      he.comp_continuousOn fun s hs => ((hx s hs.1).2.continuousWithinAt).mono
        Icc_subset_Ici_self
    have hx0r : e (x 0) ≤ r := by rw [hx0]; exact hx₀.1
    obtain ⟨s, hs, hsr⟩ := intermediate_value_Icc ht hxc ⟨hx0r, hlt.le⟩
    exact absurd (hβS _ hsr) (not_lt.2 (hVle s hs.1))
  refine ⟨r, δ, lt_min hδ' hr, min_le_right _ _, min_le_left _ _, Ω, hΩc, hΩD,
    fun x hx => hΩsub hx, fun x₀ hx₀ => ?_, fun x₀ hx₀ => ⟨?_, hstay x₀ hx₀⟩⟩
  · -- the Euclidean ball of radius `δ` lies in `Ω`
    have hlt : e x₀ < r := hx₀.trans_le (min_le_right _ _)
    refine ⟨show e x₀ ≤ r from hlt.le, show V x₀ ≤ β from ?_⟩
    have := hδ'V (x := x₀) (by
      rw [dist_zero_right]
      exact (norm_le_sqrt_dotProduct x₀).trans_lt (hx₀.trans_le (min_le_left _ _)))
    rw [hV0, Real.dist_eq, sub_zero] at this
    exact (le_abs_self _).trans this.le
  · -- existence: `Ω` is a compact sublevel set of `V` in `D ∩ {e < r}`
    set D' := D ∩ {x | e x < r}
    have hD' : IsOpen D' := hD.inter (isOpen_lt he continuous_const)
    have hΩeq : {x ∈ D' | V x ≤ β} = Ω := by
      ext x
      exact ⟨fun h => ⟨show e x ≤ r from le_of_lt h.1.2, h.2⟩,
        fun h => ⟨⟨hΩD h, hΩsub h⟩, h.2⟩⟩
    obtain ⟨x, hx, hx0⟩ := exists_isODESolutionOn_of_isCompact_sublevel hD'
      (hf.mono inter_subset_left) (hVd.mono inter_subset_left)
      (fun x hx => hVdot x hx.1) (hΩeq ▸ hΩc) (hΩsub hx₀ |> fun h => ⟨hΩD hx₀, h⟩) hx₀.2
    exact ⟨x, fun t ht => ⟨(hx t ht).1.1, (hx t ht).2⟩, hx0⟩

/-- **Exponential bound.** If `c₁‖x‖₂² ≤ V(x) ≤ c₂‖x‖₂²` and `V̇(x) ≤ -c₃‖x‖₂²` on `D`, every
solution on `[0, ∞)` inside `D` satisfies `‖x(t)‖₂ ≤ √(c₂/c₁) e^{-(c₃/(2c₂))t} ‖x(0)‖₂`. -/
theorem sqrt_dotProduct_le_of_lyapunov_decay {f : (Fin n → ℝ) → Fin n → ℝ}
    {D : Set (Fin n → ℝ)} {V : (Fin n → ℝ) → ℝ} (hD : IsOpen D) (hV : DifferentiableOn ℝ V D)
    {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 ≤ c₃)
    (hbounds : ∀ x ∈ D, c₁ * (x ⬝ᵥ x) ≤ V x ∧ V x ≤ c₂ * (x ⬝ᵥ x))
    (hdecay : ∀ x ∈ D, fderiv ℝ V x (f x) ≤ -c₃ * (x ⬝ᵥ x)) {x : ℝ → Fin n → ℝ}
    (hx : IsODESolutionOn f D (Ici 0) x) :
    ∀ t, 0 ≤ t → Real.sqrt (x t ⬝ᵥ x t) ≤
      Real.sqrt (c₂ / c₁) * Real.exp (-(c₃ / (2 * c₂)) * t) * Real.sqrt (x 0 ⬝ᵥ x 0) := by
  intro t ht
  have hw := le_exp_mul_of_deriv_le_neg_mul (fun s => V (x s))
    (fun s => fderiv ℝ V (x s) (f (x s))) (c₃ / c₂)
    (fun s hs => hasDerivWithinAt_comp_of_isODESolutionOn hD hV hx (mem_Ici.2 hs))
    (fun s hs => by
      have h1 := hdecay _ (hx s (mem_Ici.2 hs)).1
      have h2 := (hbounds _ (hx s (mem_Ici.2 hs)).1).2
      have h3 : c₃ / c₂ * V (x s) ≤ c₃ * (x s ⬝ᵥ x s) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hc₂]
        nlinarith
      change fderiv ℝ V (x s) (f (x s)) ≤ -(c₃ / c₂) * V (x s)
      linarith) t ht
  have hlo := (hbounds _ (hx t (mem_Ici.2 ht)).1).1
  have hhi := (hbounds _ (hx 0 (mem_Ici.2 le_rfl)).1).2
  set E := Real.exp (-(c₃ / c₂) * t)
  have hE : 0 < E := Real.exp_pos _
  have hq : x t ⬝ᵥ x t ≤ c₂ / c₁ * E * (x 0 ⬝ᵥ x 0) := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hc₁]
    nlinarith
  have hsqE : Real.sqrt E = Real.exp (-(c₃ / (2 * c₂)) * t) := by
    rw [Real.sqrt_eq_iff_mul_self_eq hE.le (Real.exp_pos _).le, ← Real.exp_add]
    simp only [E]
    congr 1
    field_simp
    ring
  calc Real.sqrt (x t ⬝ᵥ x t) ≤ Real.sqrt (c₂ / c₁ * E * (x 0 ⬝ᵥ x 0)) := Real.sqrt_le_sqrt hq
    _ = Real.sqrt (c₂ / c₁) * Real.exp (-(c₃ / (2 * c₂)) * t) * Real.sqrt (x 0 ⬝ᵥ x 0) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), hsqE]

end S3

/-! ## From `Stability/Lyapunov.lean` -/

section S4

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix
variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Dictionary entry `IsLyapunovStable` (book l09:def:stable; module `Stability/Lyapunov`): the
origin of `ẋ = f(x)` on `D` is stable in the sense of Lyapunov: for every `ε > 0` there is `δ > 0`
such that from every `x₀` with `‖x₀‖₂ < δ` a solution exists on `[0, ∞)` (inside `D`) and every such
solution satisfies `‖x(t)‖₂ < ε` for all `t ≥ 0`. "Unstable" is `¬ IsLyapunovStable f D`.
DECISION: the book's "the solution `x(t)`, for all `t ≥ 0`" is read as "a solution exists on
`[0, ∞)`, and every solution on `[0, ∞)` obeys the bound" (under the standing local Lipschitz
assumption solutions are unique, so this is "the" solution). Euclidean norm `√(x ⬝ᵥ x)`
(`conv-norms-Rn`). -/
@[blueprint "def:isLyapunovStable"
  (title := "Stability")
  (statement := /-- Let $f : \mathbb{R}^n \to \mathbb{R}^n$ and $D \subseteq \mathbb{R}^n$. The
    origin of $\dot x = f(x)$ on $D$ is \emph{stable} (in the sense of Lyapunov) if for every
    $\varepsilon > 0$ there is $\delta > 0$ such that for every $x_0$ with
    $\lVert x_0\rVert_2 < \delta$:
    \begin{itemize}
    \item a solution $x$ on $[0, \infty)$ in $D$ (\cref{def:isODESolutionOn}) with $x(0) = x_0$
      exists, and
    \item every such solution satisfies $\lVert x(t)\rVert_2 < \varepsilon$ for all $t \ge 0$.
    \end{itemize}

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~9.2.
  -/)]
def IsLyapunovStable (f : (Fin n → ℝ) → Fin n → ℝ) (D : Set (Fin n → ℝ)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x₀ : Fin n → ℝ, Real.sqrt (x₀ ⬝ᵥ x₀) < δ →
    (∃ x, IsODESolutionOn f D (Set.Ici 0) x ∧ x 0 = x₀) ∧
    ∀ x, IsODESolutionOn f D (Set.Ici 0) x → x 0 = x₀ →
      ∀ t, 0 ≤ t → Real.sqrt (x t ⬝ᵥ x t) < ε

/-- Dictionary entry `IsAsymptoticallyStable` (book l09:def:as; module `Stability/Lyapunov`):
the origin of `ẋ = f(x)` on `D` is asymptotically stable: it is stable and there is `δ₀ > 0` such
that from every `x₀` with `‖x₀‖₂ < δ₀` a solution exists on `[0, ∞)` and every such solution has
`‖x(t)‖₂ → 0` as `t → ∞`. Solutions read as in `IsLyapunovStable`. -/
@[blueprint "def:isAsymptoticallyStable"
  (title := "Asymptotic stability")
  (statement := /-- The origin of $\dot x = f(x)$ on $D$ is \emph{asymptotically stable} if it is
    stable (\cref{def:isLyapunovStable}) and there is $\delta_0 > 0$ such that for every $x_0$ with
    $\lVert x_0\rVert_2 < \delta_0$ a solution on $[0, \infty)$ in $D$ with $x(0) = x_0$ exists
    (\cref{def:isODESolutionOn}), and every such solution has
    $\lVert x(t)\rVert_2 \to 0$ as $t \to \infty$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~9.3.
  -/)]
def IsAsymptoticallyStable (f : (Fin n → ℝ) → Fin n → ℝ) (D : Set (Fin n → ℝ)) : Prop :=
  IsLyapunovStable f D ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ x₀ : Fin n → ℝ, Real.sqrt (x₀ ⬝ᵥ x₀) < δ₀ →
    (∃ x, IsODESolutionOn f D (Set.Ici 0) x ∧ x 0 = x₀) ∧
    ∀ x, IsODESolutionOn f D (Set.Ici 0) x → x 0 = x₀ →
      Tendsto (fun t => Real.sqrt (x t ⬝ᵥ x t)) atTop (𝓝 0)

/-- Dictionary entry `regionOfAttraction` (book l09:def:roa; module `Stability/Lyapunov`): the
region of attraction of the origin of `ẋ = f(x)` on `D`: the initial states `x₀` from which a
solution exists on `[0, ∞)` and every such solution converges to the origin. DECISION: defined for
every system; the book names it only when the origin is asymptotically stable, the hypothesis of
every statement that uses it. -/
@[blueprint "def:regionOfAttraction"
  (title := "Region of attraction")
  (statement := /-- The \emph{region of attraction} of the origin of $\dot x = f(x)$ on $D$ is
    the set of initial states $x_0$ from which a solution $x$ on $[0, \infty)$ in $D$ with
    $x(0) = x_0$ exists (\cref{def:isODESolutionOn}) and every such solution converges to the
    origin.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~9.4.
  -/)]
def regionOfAttraction (f : (Fin n → ℝ) → Fin n → ℝ) (D : Set (Fin n → ℝ)) :
    Set (Fin n → ℝ) :=
  {x₀ | (∃ x, IsODESolutionOn f D (Set.Ici 0) x ∧ x 0 = x₀) ∧
    ∀ x, IsODESolutionOn f D (Set.Ici 0) x → x 0 = x₀ → Tendsto x atTop (𝓝 0)}

/-- Dictionary entry `IsGloballyAsymptoticallyStable` (book l09:def:roa; module
`Stability/Lyapunov`): the origin is asymptotically stable and its region of attraction is all of
`ℝⁿ` (so `D = ℝⁿ`). -/
@[blueprint "def:isGloballyAsymptoticallyStable"
  (title := "Global asymptotic stability")
  (statement := /-- The origin of $\dot x = f(x)$ on $D$ is \emph{globally asymptotically
    stable} if it is asymptotically stable (\cref{def:isAsymptoticallyStable}) and its region of
    attraction (\cref{def:regionOfAttraction}) is all of $\mathbb{R}^n$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~9.4.
  -/)]
def IsGloballyAsymptoticallyStable (f : (Fin n → ℝ) → Fin n → ℝ) (D : Set (Fin n → ℝ)) : Prop :=
  IsAsymptoticallyStable f D ∧ regionOfAttraction f D = Set.univ

/-- Dictionary entry `IsExponentiallyStable` (book l09:def:es; module `Stability/Lyapunov`):
there are `M ≥ 1`, `μ > 0`, `δ₀ > 0` such that from every `x₀` with `‖x₀‖₂ < δ₀` a solution exists
on `[0, ∞)` and every such solution satisfies `‖x(t)‖₂ ≤ M e^{-μt} ‖x₀‖₂` for all `t ≥ 0` (`μ` a
decay rate, `M` an overshoot bound). Solutions read as in `IsLyapunovStable`. -/
@[blueprint "def:isExponentiallyStable"
  (title := "Exponential stability")
  (statement := /-- The origin of $\dot x = f(x)$ on $D$ is \emph{exponentially stable} if there
    are $M \ge 1$, $\mu > 0$ and $\delta_0 > 0$ such that for every $x_0$ with
    $\lVert x_0\rVert_2 < \delta_0$ a solution on $[0, \infty)$ in $D$ with $x(0) = x_0$ exists
    (\cref{def:isODESolutionOn}), and every such solution satisfies
    \[
    \lVert x(t)\rVert_2 \le M e^{-\mu t}\lVert x_0\rVert_2 \qquad \text{for all } t \ge 0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~9.5.
  -/)]
def IsExponentiallyStable (f : (Fin n → ℝ) → Fin n → ℝ) (D : Set (Fin n → ℝ)) : Prop :=
  ∃ M μ δ₀ : ℝ, 1 ≤ M ∧ 0 < μ ∧ 0 < δ₀ ∧ ∀ x₀ : Fin n → ℝ, Real.sqrt (x₀ ⬝ᵥ x₀) < δ₀ →
    (∃ x, IsODESolutionOn f D (Set.Ici 0) x ∧ x 0 = x₀) ∧
    ∀ x, IsODESolutionOn f D (Set.Ici 0) x → x 0 = x₀ → ∀ t, 0 ≤ t →
      Real.sqrt (x t ⬝ᵥ x t) ≤ M * Real.exp (-μ * t) * Real.sqrt (x₀ ⬝ᵥ x₀)

/-- Dictionary entry `IsGloballyExponentiallyStable` (book l09:def:es; module
`Stability/Lyapunov`): the bound of `IsExponentiallyStable` holds, with one pair `M ≥ 1`, `μ > 0`,
for every initial state `x₀ ∈ ℝⁿ`. -/
@[blueprint "def:isGloballyExponentiallyStable"
  (title := "Global exponential stability")
  (statement := /-- The origin of $\dot x = f(x)$ on $D$ is \emph{globally exponentially stable}
    if there are $M \ge 1$ and $\mu > 0$ such that for every $x_0 \in \mathbb{R}^n$ a solution on
    $[0, \infty)$ in $D$ with $x(0) = x_0$ exists (\cref{def:isODESolutionOn}), and every such
    solution satisfies $\lVert x(t)\rVert_2 \le M e^{-\mu t}\lVert x_0\rVert_2$ for all $t \ge 0$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~9.5.
  -/)]
def IsGloballyExponentiallyStable (f : (Fin n → ℝ) → Fin n → ℝ) (D : Set (Fin n → ℝ)) : Prop :=
  ∃ M μ : ℝ, 1 ≤ M ∧ 0 < μ ∧ ∀ x₀ : Fin n → ℝ,
    (∃ x, IsODESolutionOn f D (Set.Ici 0) x ∧ x 0 = x₀) ∧
    ∀ x, IsODESolutionOn f D (Set.Ici 0) x → x 0 = x₀ → ∀ t, 0 ≤ t →
      Real.sqrt (x t ⬝ᵥ x t) ≤ M * Real.exp (-μ * t) * Real.sqrt (x₀ ⬝ᵥ x₀)

/-- Dictionary entry `IsRadiallyUnbounded` (book l09:def:pdf; module `Stability/Lyapunov`):
`V : ℝⁿ → ℝ` is radially unbounded: `V(x) → ∞` as `‖x‖₂ → ∞`, i.e. for every `M` there is `R` with
`V(x) ≥ M` whenever `‖x‖₂ ≥ R`. DECISION: a predicate on `V` alone; the book's "`D = ℝⁿ`" is the
hypothesis `D = Set.univ` of the statements that use it. -/
@[blueprint "def:isRadiallyUnbounded"
  (title := "Radially unbounded function")
  (statement := /-- A function $V : \mathbb{R}^n \to \mathbb{R}$ is \emph{radially unbounded} if
    for every $M \in \mathbb{R}$ there is $R \in \mathbb{R}$ with $V(x) \ge M$ whenever
    $\lVert x\rVert_2 \ge R$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~9.6.
  -/)]
def IsRadiallyUnbounded (V : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ M : ℝ, ∃ R : ℝ, ∀ x : Fin n → ℝ, R ≤ Real.sqrt (x ⬝ᵥ x) → M ≤ V x

/-- Dictionary entry `lieDeriv` (book l09:def:lie; module `Stability/Lyapunov`): the derivative
of `V` along the trajectories of `ẋ = f(x)`, `V̇(x) = (∂V/∂x)(x) f(x) = ∇V(x) · f(x)`: the Fréchet
derivative of `V` at `x` applied to `f(x)`. A junk value (`0`) where `V` is not differentiable;
every statement assumes `V` continuously differentiable on the open set `D`. -/
@[blueprint "def:lieDeriv"
  (title := "Derivative along trajectories")
  (statement := /-- Let $V : \mathbb{R}^n \to \mathbb{R}$ and $f : \mathbb{R}^n \to \mathbb{R}^n$.
    The \emph{derivative of $V$ along the trajectories of} $\dot x = f(x)$ is
    \[
    \dot V(x) = \frac{\partial V}{\partial x}(x)\, f(x),
    \]
    the derivative of $V$ at $x$ applied to $f(x)$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~9.7.
  -/)]
noncomputable def lieDeriv (V : (Fin n → ℝ) → ℝ) (f : (Fin n → ℝ) → Fin n → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  fderiv ℝ V x (f x)

/-- Dictionary entry `IsPosInvariantSet` (book l09:def:invariant; module `Stability/Lyapunov`):
`S ⊆ D` is positively invariant for `ẋ = f(x)`: from every `x₀ ∈ S` a solution exists on `[0, ∞)`,
and every solution on `[0, ∞)` starting in `S` remains in `S` for all `t ≥ 0`. DECISION: "remains in
`S` for all `t ≥ 0`" is read as including that the solution is defined for all `t ≥ 0` (as the proof
of l09:thm:stable shows for the sublevel sets). -/
@[blueprint "def:isPosInvariantSet"
  (title := "Positively invariant set")
  (statement := /-- A set $S$ is \emph{positively invariant} for $\dot x = f(x)$ on $D$ if
    $S \subseteq D$ and, for every $x_0 \in S$, a solution $x$ on $[0, \infty)$ in $D$ with
    $x(0) = x_0$ exists (\cref{def:isODESolutionOn}) and every such solution satisfies
    $x(t) \in S$ for all $t \ge 0$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~9.8.
  -/)]
def IsPosInvariantSet (f : (Fin n → ℝ) → Fin n → ℝ) (D S : Set (Fin n → ℝ)) : Prop :=
  S ⊆ D ∧ ∀ x₀ ∈ S, (∃ x, IsODESolutionOn f D (Set.Ici 0) x ∧ x 0 = x₀) ∧
    ∀ x, IsODESolutionOn f D (Set.Ici 0) x → x 0 = x₀ → ∀ t, 0 ≤ t → x t ∈ S

/-- `l09:pro:hierarchy` (part: implications) Exponential stability implies asymptotic stability,
and asymptotic stability implies stability. -/
private theorem stability_hierarchy (D : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → Fin n → ℝ) (hD :
    IsOpen D)
    (h0 : (0 : Fin n → ℝ) ∈ D) (hf : LocallyLipschitzOn D f) (hf0 : f 0 = 0) :
    (IsExponentiallyStable f D → IsAsymptoticallyStable f D) ∧
    (IsAsymptoticallyStable f D → IsLyapunovStable f D) := by
  have _ := hD; have _ := h0; have _ := hf; have _ := hf0
  refine ⟨fun ⟨M, μ, δ₀, hM, hμ, hδ₀, h⟩ => ⟨fun ε hε => ?_, δ₀, hδ₀, fun x₀ hx₀ =>
    ⟨(h x₀ hx₀).1, fun x hx hx0 => ?_⟩⟩, fun h => h.1⟩
  · have hM0 : 0 < M := by linarith
    refine ⟨min δ₀ (ε / M), lt_min hδ₀ (div_pos hε hM0), fun x₀ hx₀ => ⟨(h x₀ (hx₀.trans_le
      (min_le_left _ _))).1, fun x hx hx0 t ht => ?_⟩⟩
    have hb := (h x₀ (hx₀.trans_le (min_le_left _ _))).2 x hx hx0 t ht
    have he : Real.exp (-μ * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have hn := Real.sqrt_nonneg (x₀ ⬝ᵥ x₀)
    have h1 : Real.sqrt (x₀ ⬝ᵥ x₀) < ε / M := hx₀.trans_le (min_le_right _ _)
    calc _ ≤ M * Real.exp (-μ * t) * Real.sqrt (x₀ ⬝ᵥ x₀) := hb
      _ ≤ M * 1 * Real.sqrt (x₀ ⬝ᵥ x₀) := by gcongr
      _ < M * 1 * (ε / M) := by gcongr
      _ = ε := by field_simp
  · have hlim : Tendsto (fun t => M * Real.exp (-μ * t) * Real.sqrt (x₀ ⬝ᵥ x₀)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => Real.exp (-μ * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
      simpa using (h1.const_mul M).mul_const (Real.sqrt (x₀ ⬝ᵥ x₀))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun t => Real.sqrt_nonneg _) ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact (h x₀ hx₀).2 x hx hx0 t ht

/-- Helper (no book label, l09:ex:scalar): the Euclidean norm of a scalar state. -/
lemma sqrt_dotProduct_fin_one (x : Fin 1 → ℝ) : Real.sqrt (x ⬝ᵥ x) = |x 0| := by
  simp [dotProduct, Real.sqrt_mul_self_eq_abs]

/-- Helper (no book label, l09:ex:scalar): a scalar state solves `ẋ = φ(x)` on `[0, ∞)` iff its
coordinate does. -/
lemma isODESolutionOn_fin_one_iff (φ : ℝ → ℝ) (x : ℝ → Fin 1 → ℝ) :
    IsODESolutionOn (fun y : Fin 1 → ℝ => ![φ (y 0)]) Set.univ (Set.Ici 0) x ↔
      ∀ t, 0 ≤ t → HasDerivWithinAt (fun s => x s 0) (φ (x t 0)) (Set.Ici 0) t := by
  simp only [IsODESolutionOn, Set.mem_univ, true_and, Set.mem_Ici, hasDerivWithinAt_pi,
    Fin.forall_fin_one]
  rfl

/-- Helper (no book label, l09:ex:scalar): `ẋ = φ(x)` with `φ` continuously differentiable has a
locally Lipschitz right-hand side. -/
lemma locallyLipschitzOn_fin_one {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    LocallyLipschitzOn Set.univ (fun y : Fin 1 → ℝ => ![φ (y 0)]) := by
  rw [locallyLipschitzOn_univ]
  apply ContDiff.locallyLipschitz (𝕂 := ℝ)
  rw [contDiff_pi]
  intro i
  fin_cases i
  exact hφ.comp (contDiff_apply ℝ (fun _ : Fin 1 => ℝ) (0 : Fin 1))

/-- Helper (no book label, l09:ex:cubic): `x(t) = x₀/√(1 + 2x₀²t)` solves `ẋ = -x³`
for `t ≥ 0`. -/
lemma hasDerivAt_cubic_sol (x₀ t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (fun s => x₀ / Real.sqrt (1 + 2 * x₀ ^ 2 * s))
      (-(x₀ / Real.sqrt (1 + 2 * x₀ ^ 2 * t)) ^ 3) t := by
  have hw : 0 < 1 + 2 * x₀ ^ 2 * t := by positivity
  have h1 : HasDerivAt (fun s => 1 + 2 * x₀ ^ 2 * s) (2 * x₀ ^ 2) t := by
    simpa using ((hasDerivAt_id t).const_mul (2 * x₀ ^ 2)).const_add 1
  have hs := Real.sqrt_pos.2 hw
  refine ((hasDerivAt_const t x₀).div (h1.sqrt hw.ne') hs.ne').congr_deriv ?_
  have hsq := Real.sq_sqrt hw.le
  field_simp
  ring

/-- Helper (no book label, l09:ex:cubic): `x(t) = x₀/√(1 + 2x₀²t)` is a solution of `ẋ = -x³` on
`[0, ∞)`. -/
lemma isODESolutionOn_cubic (x₀ : ℝ) :
    IsODESolutionOn (fun y : Fin 1 → ℝ => ![-y 0 ^ 3]) Set.univ (Set.Ici 0)
      (fun t => ![x₀ / Real.sqrt (1 + 2 * x₀ ^ 2 * t)]) :=
  (isODESolutionOn_fin_one_iff (fun s => -s ^ 3) _).2 fun t ht =>
    (hasDerivAt_cubic_sol x₀ t ht).hasDerivWithinAt

/-- Helper (no book label, l09:ex:cubic): every solution of `ẋ = -x³` on `[0, ∞)` is
`x(t) = x₀/√(1 + 2x₀²t)`. -/
lemma eq_cubic_of_isODESolutionOn {x : ℝ → Fin 1 → ℝ}
    (hx : IsODESolutionOn (fun y : Fin 1 → ℝ => ![-y 0 ^ 3]) Set.univ (Set.Ici 0) x) :
    ∀ t, 0 ≤ t → x t 0 = x 0 0 / Real.sqrt (1 + 2 * x 0 0 ^ 2 * t) := by
  intro t ht
  have h := IsODESolutionOn.eq_of_locallyLipschitzOn
    (locallyLipschitzOn_fin_one (φ := fun s => -s ^ 3) (by fun_prop)) hx
    (isODESolutionOn_cubic (x 0 0)) (by ext i; fin_cases i; simp) t ht
  simpa using congrFun h 0

/-- Helper (no book label, l09:ex:cubic): the solution of `ẋ = -x³` does not grow:
`|x(t)| ≤ |x₀|`. -/
lemma abs_cubic_sol_le (x₀ t : ℝ) (ht : 0 ≤ t) :
    |x₀ / Real.sqrt (1 + 2 * x₀ ^ 2 * t)| ≤ |x₀| := by
  have h1 : 1 ≤ Real.sqrt (1 + 2 * x₀ ^ 2 * t) := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg x₀])
  rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < Real.sqrt (1 + 2 * x₀ ^ 2 * t))]
  exact div_le_self (abs_nonneg _) h1

/-- Helper (no book label, l09:ex:cubic): the solution of `ẋ = -x³` tends to `0`. -/
lemma tendsto_cubic_sol (x₀ : ℝ) :
    Tendsto (fun t => x₀ / Real.sqrt (1 + 2 * x₀ ^ 2 * t)) atTop (𝓝 0) := by
  rcases eq_or_ne x₀ 0 with h | h
  · subst h; simp
  have hc : 0 < 2 * x₀ ^ 2 := by positivity
  have h1 : Tendsto (fun t => 1 + 2 * x₀ ^ 2 * t) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop hc)
  exact tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp h1)

/-- Helper (no book label, l09:ex:cubic, l09:pro:hierarchy): the origin of `ẋ = -x³` is stable:
`δ = ε`. -/
lemma isLyapunovStable_cubic :
    IsLyapunovStable (fun y : Fin 1 → ℝ => ![-y 0 ^ 3]) Set.univ := by
  intro ε hε
  refine ⟨ε, hε, fun x₀ hx₀ => ⟨⟨_, isODESolutionOn_cubic (x₀ 0), ?_⟩, fun x hx h0 t ht => ?_⟩⟩
  · ext i; fin_cases i; simp
  · rw [sqrt_dotProduct_fin_one] at hx₀ ⊢
    rw [eq_cubic_of_isODESolutionOn hx t ht, h0]
    exact (abs_cubic_sol_le _ t ht).trans_lt hx₀

/-- Helper (no book label, l09:ex:cubic, l09:pro:hierarchy): every solution of `ẋ = -x³` tends to
the origin. -/
lemma tendsto_zero_cubic {x : ℝ → Fin 1 → ℝ}
    (hx : IsODESolutionOn (fun y : Fin 1 → ℝ => ![-y 0 ^ 3]) Set.univ (Set.Ici 0) x) :
    Tendsto x atTop (𝓝 0) := by
  rw [tendsto_pi_nhds]
  intro i
  fin_cases i
  refine (tendsto_cubic_sol (x 0 0)).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact (eq_cubic_of_isODESolutionOn hx t ht).symm

/-- Helper (no book label, l09:ex:cubic, l09:pro:hierarchy): the origin of `ẋ = -x³` is globally
asymptotically stable. -/
@[blueprint "lem:isGloballyAsymptoticallyStable-cubic"
  (title := "The cubic system is globally asymptotically stable")
  (latexEnv := "lemma")
  (statement := /-- The origin of $\dot x = -x^3$ on $\mathbb{R}$ is globally asymptotically
    stable (\cref{def:isGloballyAsymptoticallyStable}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~9.2.
  -/)
  (proof := /-- The solution from $x_0$ is $x(t) = x_0/\sqrt{1 + 2x_0^2 t}$, which is defined
    for all $t \ge 0$, satisfies $\lvert x(t)\rvert \le \lvert x_0\rvert$ and tends to $0$; it is
    the only solution by local Lipschitz continuity. -/)]
lemma isGloballyAsymptoticallyStable_cubic :
    IsGloballyAsymptoticallyStable (fun y : Fin 1 → ℝ => ![-y 0 ^ 3]) Set.univ := by
  have hex : ∀ x₀ : Fin 1 → ℝ, ∃ x, IsODESolutionOn (fun y : Fin 1 → ℝ => ![-y 0 ^ 3])
      Set.univ (Set.Ici 0) x ∧ x 0 = x₀ := fun x₀ =>
    ⟨_, isODESolutionOn_cubic (x₀ 0), by ext i; fin_cases i; simp⟩
  refine ⟨⟨isLyapunovStable_cubic, 1, one_pos, fun x₀ _ => ⟨hex x₀, fun x hx _ => ?_⟩⟩, ?_⟩
  · have := (tendsto_zero_cubic hx).norm
    simp only [norm_zero] at this
    refine this.congr fun t => ?_
    rw [sqrt_dotProduct_fin_one, Pi.norm_def]
    simp
  · exact Set.eq_univ_of_forall fun x₀ => ⟨hex x₀, fun x hx _ => tendsto_zero_cubic hx⟩

/-- Helper (no book label, l09:ex:cubic, l09:pro:hierarchy): the origin of `ẋ = -x³` is not
exponentially stable. -/
@[blueprint "lem:not-isExponentiallyStable-cubic"
  (title := "The cubic system is not exponentially stable")
  (latexEnv := "lemma")
  (statement := /-- The origin of $\dot x = -x^3$ on $\mathbb{R}$ is not exponentially stable
    (\cref{def:isExponentiallyStable}). With \cref{lem:isGloballyAsymptoticallyStable-cubic},
    asymptotic stability does not imply exponential stability.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~9.2.
  -/)
  (proof := /-- The solution $x_0/\sqrt{1 + 2x_0^2 t}$ decays like $t^{-1/2}$, which no bound
    $M e^{-\mu t}\lvert x_0\rvert$ with $\mu > 0$ dominates for large $t$. -/)]
lemma not_isExponentiallyStable_cubic :
    ¬ IsExponentiallyStable (fun y : Fin 1 → ℝ => ![-y 0 ^ 3]) Set.univ := by
  rintro ⟨M, μ, δ₀, hM, hμ, hδ₀, h⟩
  set a : ℝ := min (δ₀ / 2) (Real.sqrt μ / 2)
  have ha : 0 < a := lt_min (by linarith) (by have := Real.sqrt_pos.2 hμ; linarith)
  have ha2 : a ^ 2 < μ := by
    have h1 : a ≤ Real.sqrt μ / 2 := min_le_right _ _
    have h2 := Real.sq_sqrt hμ.le
    nlinarith [Real.sqrt_nonneg μ]
  have hx₀ : Real.sqrt (![a] ⬝ᵥ ![a]) < δ₀ := by
    rw [sqrt_dotProduct_fin_one]
    simp only [Matrix.cons_val_zero, abs_of_pos ha]
    linarith [min_le_left (δ₀ / 2) (Real.sqrt μ / 2)]
  have hb := (h ![a] hx₀).2 _ (isODESolutionOn_cubic a) (by ext i; fin_cases i; simp)
  -- `e^{-(μ - a²)t} → 0`, so eventually it is below `1/M`.
  have hlim : Tendsto (fun t : ℝ => Real.exp (-(μ - a ^ 2) * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
  have hM0 : 0 < M := by linarith
  obtain ⟨t, ht, ht0⟩ := ((hlim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / M))).and
    (eventually_ge_atTop 0)).exists
  have hbt := hb t ht0
  simp only [sqrt_dotProduct_fin_one, Matrix.cons_val_zero, abs_of_pos ha] at hbt
  rw [abs_div, abs_of_pos ha, abs_of_pos (Real.sqrt_pos.2 (by positivity))] at hbt
  have hw : 0 < 1 + 2 * a ^ 2 * t := by positivity
  have hs := Real.sqrt_pos.2 hw
  -- `√(1 + 2a²t) ≤ e^{a²t}`
  have hsq : Real.sqrt (1 + 2 * a ^ 2 * t) ≤ Real.exp (a ^ 2 * t) := by
    rw [Real.sqrt_le_left (Real.exp_pos _).le, ← Real.exp_nat_mul]
    have := Real.add_one_le_exp (2 * a ^ 2 * t)
    push_cast
    rw [← mul_assoc]; linarith
  have h1 : 1 ≤ M * Real.exp (-μ * t) * Real.sqrt (1 + 2 * a ^ 2 * t) := by
    rw [div_le_iff₀ hs] at hbt
    nlinarith
  have h2 : M * Real.exp (-μ * t) * Real.sqrt (1 + 2 * a ^ 2 * t) ≤
      M * Real.exp (-(μ - a ^ 2) * t) := by
    rw [mul_assoc, show -(μ - a ^ 2) * t = -μ * t + a ^ 2 * t by ring, Real.exp_add]
    gcongr
  have h3 : M * Real.exp (-(μ - a ^ 2) * t) < 1 := by
    calc M * Real.exp (-(μ - a ^ 2) * t) < M * (1 / M) := by gcongr
      _ = 1 := by field_simp
  linarith

/-- Helper (no book label, l09:ex:oscstable): a linear vector field is locally Lipschitz. -/
lemma locallyLipschitzOn_mulVec (A : Matrix (Fin n) (Fin n) ℝ) (D : Set (Fin n → ℝ)) :
    LocallyLipschitzOn D (fun y => A *ᵥ y) :=
  (Matrix.mulVecLin A).toContinuousLinearMap.lipschitzWith.locallyLipschitz.locallyLipschitzOn

/-- Helper (no book label, l09:ex:oscstable): the rotation `x(t) = [cos t  sin t; -sin t  cos t]x₀`
solves `ẋ = [0 1; -1 0]x`. -/
lemma isODESolutionOn_rotation (x₀ : Fin 2 → ℝ) :
    IsODESolutionOn (fun y => !![0, 1; -1, 0] *ᵥ y) Set.univ (Set.Ici 0)
      (fun t => !![Real.cos t, Real.sin t; -Real.sin t, Real.cos t] *ᵥ x₀) := by
  intro t _
  refine ⟨trivial, HasDerivAt.hasDerivWithinAt ?_⟩
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simp only [mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, empty_val', cons_val_fin_one, Fin.zero_eta]
    convert ((Real.hasDerivAt_cos t).mul_const (x₀ 0)).add
      ((Real.hasDerivAt_sin t).mul_const (x₀ 1)) using 1
    simp
  · simp only [mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, empty_val', cons_val_fin_one, Fin.mk_one]
    convert ((Real.hasDerivAt_sin t).neg.mul_const (x₀ 0)).add
      ((Real.hasDerivAt_cos t).mul_const (x₀ 1)) using 1
    simp
    ring

/-- Helper (no book label, l09:ex:oscstable): every solution of `ẋ = [0 1; -1 0]x` on `[0, ∞)` is
the rotation of its initial state. -/
lemma eq_rotation_of_isODESolutionOn {x : ℝ → Fin 2 → ℝ}
    (hx : IsODESolutionOn (fun y => !![0, 1; -1, 0] *ᵥ y) Set.univ (Set.Ici 0) x) :
    ∀ t, 0 ≤ t → x t = !![Real.cos t, Real.sin t; -Real.sin t, Real.cos t] *ᵥ x 0 :=
  IsODESolutionOn.eq_of_locallyLipschitzOn (locallyLipschitzOn_mulVec _ _) hx
    (isODESolutionOn_rotation (x 0)) (by
      ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two])

/-- Helper (no book label, l09:ex:oscstable): rotations preserve the Euclidean norm. -/
lemma rotation_dotProduct (t : ℝ) (v : Fin 2 → ℝ) :
    (!![Real.cos t, Real.sin t; -Real.sin t, Real.cos t] *ᵥ v) ⬝ᵥ
      (!![Real.cos t, Real.sin t; -Real.sin t, Real.cos t] *ᵥ v) = v ⬝ᵥ v := by
  simp only [mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
    cons_val_one, empty_val', cons_val_fin_one]
  linear_combination (v 0 ^ 2 + v 1 ^ 2) * Real.sin_sq_add_cos_sq t

/-- Helper (no book label, l09:ex:oscstable, l09:pro:hierarchy): the origin of the harmonic
oscillator is stable (`δ = ε`). -/
@[blueprint "lem:isLyapunovStable-rotation"
  (title := "The harmonic oscillator is stable")
  (latexEnv := "lemma")
  (statement := /-- The origin of the harmonic oscillator
    $\dot x = \begin{bmatrix} 0 & 1 \\ -1 & 0 \end{bmatrix} x$ on $\mathbb{R}^2$ is stable
    (\cref{def:isLyapunovStable}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~9.2.
  -/)
  (proof := /-- Every solution is a rotation of its initial state, so
    $\lVert x(t)\rVert_2 = \lVert x(0)\rVert_2$; take $\delta = \varepsilon$. -/)]
lemma isLyapunovStable_rotation :
    IsLyapunovStable (fun y => !![(0 : ℝ), 1; -1, 0] *ᵥ y) Set.univ := by
  intro ε hε
  refine ⟨ε, hε, fun x₀ hx₀ => ⟨⟨_, isODESolutionOn_rotation x₀, ?_⟩, fun x hx h0 t ht => ?_⟩⟩
  · ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
  · rw [eq_rotation_of_isODESolutionOn hx t ht, rotation_dotProduct, h0]
    exact hx₀

/-- Helper (no book label, l09:ex:oscstable, l09:pro:hierarchy): the origin of the harmonic
oscillator is not asymptotically stable. -/
@[blueprint "lem:not-isAsymptoticallyStable-rotation"
  (title := "The harmonic oscillator is not asymptotically stable")
  (latexEnv := "lemma")
  (statement := /-- The origin of the harmonic oscillator
    $\dot x = \begin{bmatrix} 0 & 1 \\ -1 & 0 \end{bmatrix} x$ on $\mathbb{R}^2$ is not
    asymptotically stable (\cref{def:isAsymptoticallyStable}). So stability does not imply
    asymptotic stability.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~9.2.
  -/)
  (proof := /-- Solutions keep their norm, so no solution from $x_0 \ne 0$ tends to the
    origin. -/)]
lemma not_isAsymptoticallyStable_rotation :
    ¬ IsAsymptoticallyStable (fun y => !![(0 : ℝ), 1; -1, 0] *ᵥ y) Set.univ := by
  rintro ⟨_, δ, hδ, h⟩
  have hv : Real.sqrt (![δ / 2, 0] ⬝ᵥ ![δ / 2, 0]) = δ / 2 := by
    simp [dotProduct, Fin.sum_univ_two, Real.sqrt_mul_self (by linarith : (0 : ℝ) ≤ δ / 2)]
  have hx0 : (fun t => !![Real.cos t, Real.sin t; -Real.sin t, Real.cos t] *ᵥ ![δ / 2, 0]) 0 =
      ![δ / 2, 0] := by
    ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
  have hb := (h ![δ / 2, 0] (by rw [hv]; linarith)).2 _ (isODESolutionOn_rotation _) hx0
  have hc : Tendsto (fun t => Real.sqrt
      ((!![Real.cos t, Real.sin t; -Real.sin t, Real.cos t] *ᵥ ![δ / 2, 0]) ⬝ᵥ
        (!![Real.cos t, Real.sin t; -Real.sin t, Real.cos t] *ᵥ ![δ / 2, 0]))) atTop
      (𝓝 (δ / 2)) := by
    simp only [rotation_dotProduct, hv, tendsto_const_nhds]
  have := tendsto_nhds_unique hb hc
  linarith

/-- `l09:pro:hierarchy` (part: strictness) Neither implication can be reversed: some system
(satisfying the standing assumption) is stable but not asymptotically stable, and some is
asymptotically but not exponentially stable.
DECISION: "cannot be reversed" is the existence of such systems, in some dimension, on `D = ℝⁿ` (the
book's witnesses: the harmonic oscillator and `ẋ = -x³`). -/
private theorem stability_hierarchy_strict :
    (∃ (k : ℕ) (f : (Fin k → ℝ) → Fin k → ℝ), LocallyLipschitzOn Set.univ f ∧ f 0 = 0 ∧
      IsLyapunovStable f Set.univ ∧ ¬ IsAsymptoticallyStable f Set.univ) ∧
    (∃ (k : ℕ) (f : (Fin k → ℝ) → Fin k → ℝ), LocallyLipschitzOn Set.univ f ∧ f 0 = 0 ∧
      IsAsymptoticallyStable f Set.univ ∧ ¬ IsExponentiallyStable f Set.univ) := by
  exact ⟨⟨2, _, locallyLipschitzOn_mulVec _ _, by simp, isLyapunovStable_rotation,
      not_isAsymptoticallyStable_rotation⟩,
    ⟨1, _, locallyLipschitzOn_fin_one (φ := fun s => -s ^ 3) (by fun_prop),
      by ext i; fin_cases i; simp, isGloballyAsymptoticallyStable_cubic.1,
      not_isExponentiallyStable_cubic⟩⟩

/-- `l09:def:lie` For `V : D → ℝ` continuously differentiable and `f : D → ℝⁿ`, the derivative of
`V` along the trajectories of `ẋ = f(x)` is `V̇(x) = (∂V/∂x)(x) f(x) = ∑ᵢ (∂V/∂xᵢ)(x) fᵢ(x) =
∇V(x) · f(x)`; along any solution, `d/dt V(x(t)) = V̇(x(t))`.
DECISION: `V̇` is `lieDeriv V f` (`fderiv ℝ V x (f x)`); `∂V/∂xᵢ` is the derivative in the
direction of the `i`-th unit vector; `D` open (so derivatives are two-sided in space); the chain
rule is stated for every solution on any set of times `I`, with the derivative within `I`. -/
private theorem lieDeriv_eq (D : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → Fin n → ℝ) (V : (Fin n → ℝ) →
    ℝ)
    (hD : IsOpen D) (hf : LocallyLipschitzOn D f) (hV : ContDiffOn ℝ 1 V D) :
    (∀ x ∈ D, lieDeriv V f x = fderiv ℝ V x (f x) ∧
      lieDeriv V f x = ∑ i, fderiv ℝ V x (Pi.single i 1) * f x i ∧
      lieDeriv V f x = (fun i => fderiv ℝ V x (Pi.single i 1)) ⬝ᵥ f x) ∧
    ∀ (I : Set ℝ) (x : ℝ → Fin n → ℝ), IsODESolutionOn f D I x → ∀ t ∈ I,
      HasDerivWithinAt (fun s => V (x s)) (lieDeriv V f (x t)) I t := by
  have _ := hf
  have hsum : ∀ x, lieDeriv V f x = ∑ i, fderiv ℝ V x (Pi.single i 1) * f x i := by
    intro x
    unfold lieDeriv
    conv_lhs => rw [← Finset.univ_sum_single (f x)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (Pi.single i (f x i) : Fin n → ℝ) = f x i • Pi.single i 1 by
      rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]
  refine ⟨fun x _ => ⟨rfl, hsum x, (hsum x).trans rfl⟩, fun I x hx t ht => ?_⟩
  have hd : DifferentiableAt ℝ V (x t) :=
    (hV.differentiableOn one_ne_zero).differentiableAt (hD.mem_nhds (hx t ht).1)
  exact hd.hasFDerivAt.comp_hasDerivWithinAt t (hx t ht).2

/-- `l09:thm:stable` Let `D ⊆ ℝⁿ` be open with `0 ∈ D`, `f : D → ℝⁿ` locally Lipschitz with
`f(0) = 0`, and `V : D → ℝ` continuously differentiable with `V(0) = 0`, `V(x) > 0` on `D \ {0}`
and `V̇(x) ≤ 0` on `D`. Then the origin is stable.
Proof: the trap `exists_lyapunov_trap` (`Stability/LyapunovSolutions`), whose existence part is the
continuation theorem of `Foundations/ODEContinuation` (formerly deferred on foundations). -/
@[blueprint "thm:isLyapunovStable-of-lyapunov"
  (title := "Lyapunov's stability theorem")
  (statement := /-- Let $D \subseteq \mathbb{R}^n$ be open with $0 \in D$, let
    $f : \mathbb{R}^n \to \mathbb{R}^n$ be locally Lipschitz on $D$ with $f(0) = 0$, and let
    $V : \mathbb{R}^n \to \mathbb{R}$ be continuously differentiable on $D$ with $V(0) = 0$,
    $V(x) > 0$ for all $x \in D \setminus \{0\}$, and $\dot V(x) \le 0$ for all $x \in D$
    (\cref{def:lieDeriv}). Then the origin is stable (\cref{def:isLyapunovStable}); in particular,
    solutions from initial states near the origin exist for all $t \ge 0$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~9.1.
  -/)
  (proof := /-- Given $\varepsilon > 0$, choose $r \le \varepsilon$ with the closed ball
    $\bar B_r \subseteq D$ and let $\alpha = \min_{\lVert x\rVert_2 = r} V(x) > 0$. Choose
    $\delta$ so that $V < \alpha$ on $B_\delta$. Along a solution from $B_\delta$, $V$ does not
    increase, so the solution cannot reach the sphere $\lVert x\rVert_2 = r$: it stays in the
    compact set $\{x \in \bar B_r : V(x) < \alpha\}$, and therefore extends to all $t \ge 0$ and
    satisfies $\lVert x(t)\rVert_2 < \varepsilon$. -/)]
theorem isLyapunovStable_of_lyapunov (D : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → Fin n → ℝ)
    (V : (Fin n → ℝ) → ℝ) (hD : IsOpen D) (h0 : (0 : Fin n → ℝ) ∈ D)
    (hf : LocallyLipschitzOn D f) (hf0 : f 0 = 0) (hV : ContDiffOn ℝ 1 V D) (hV0 : V 0 = 0)
    (hVpos : ∀ x ∈ D, x ≠ 0 → 0 < V x) (hVdot : ∀ x ∈ D, lieDeriv V f x ≤ 0) :
    IsLyapunovStable f D := by
  have _ := hf0
  intro ε hε
  obtain ⟨r, δ, hδ, -, hrε, Ω, -, -, hΩr, hball, htrap⟩ :=
    exists_lyapunov_trap hD h0 hf hV hV0 hVpos hVdot hε
  exact ⟨δ, hδ, fun x₀ hx₀ => ⟨(htrap x₀ (hball x₀ hx₀)).1, fun x hx hx0 t ht =>
    (hΩr _ ((htrap x₀ (hball x₀ hx₀)).2 x hx hx0 t ht)).trans_le hrε⟩⟩

/-- `l09:thm:es` Let `D`, `f`, `V` be as in `l09:thm:stable`, with `c₁, c₂, c₃ > 0` such that
`c₁‖x‖₂² ≤ V(x) ≤ c₂‖x‖₂²` and `V̇(x) ≤ -c₃‖x‖₂²` on `D`. Then the origin is exponentially
stable, with `‖x(t)‖₂ ≤ √(c₂/c₁) e^{-(c₃/(2c₂))t} ‖x(0)‖₂` for every `x(0)` in a neighborhood of
the origin. If `D = ℝⁿ` the bound holds for every `x(0)` and the origin is globally exponentially
stable.
DECISION: "a neighborhood of the origin" is a set `U ∈ 𝓝 0`, on which every initial state has a
solution on `[0, ∞)`, and every such solution obeys the bound.
Proof: existence from the trap of `l09:thm:stable` (globally: from the compact sublevel sets
`{V ≤ V(x₀)}`), the bound along every solution from `sqrt_dotProduct_le_of_lyapunov_decay`. -/
private theorem isExponentiallyStable_of_lyapunov (D : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → Fin n →
    ℝ)
    (V : (Fin n → ℝ) → ℝ) (hD : IsOpen D) (h0 : (0 : Fin n → ℝ) ∈ D)
    (hf : LocallyLipschitzOn D f) (hf0 : f 0 = 0) (hV : ContDiffOn ℝ 1 V D) (hV0 : V 0 = 0)
    (hVpos : ∀ x ∈ D, x ≠ 0 → 0 < V x) (hVdot : ∀ x ∈ D, lieDeriv V f x ≤ 0)
    (c₁ c₂ c₃ : ℝ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hbounds : ∀ x ∈ D, c₁ * (x ⬝ᵥ x) ≤ V x ∧ V x ≤ c₂ * (x ⬝ᵥ x))
    (hdecay : ∀ x ∈ D, lieDeriv V f x ≤ -c₃ * (x ⬝ᵥ x)) :
    IsExponentiallyStable f D ∧
    (∃ U ∈ 𝓝 (0 : Fin n → ℝ), ∀ x₀ ∈ U,
      (∃ x, IsODESolutionOn f D (Set.Ici 0) x ∧ x 0 = x₀) ∧
      ∀ x, IsODESolutionOn f D (Set.Ici 0) x → x 0 = x₀ → ∀ t, 0 ≤ t →
        Real.sqrt (x t ⬝ᵥ x t) ≤
          Real.sqrt (c₂ / c₁) * Real.exp (-(c₃ / (2 * c₂)) * t) * Real.sqrt (x₀ ⬝ᵥ x₀)) ∧
    (D = Set.univ →
      (∀ x₀ : Fin n → ℝ, (∃ x, IsODESolutionOn f D (Set.Ici 0) x ∧ x 0 = x₀) ∧
        ∀ x, IsODESolutionOn f D (Set.Ici 0) x → x 0 = x₀ → ∀ t, 0 ≤ t →
          Real.sqrt (x t ⬝ᵥ x t) ≤
            Real.sqrt (c₂ / c₁) * Real.exp (-(c₃ / (2 * c₂)) * t) * Real.sqrt (x₀ ⬝ᵥ x₀)) ∧
      IsGloballyExponentiallyStable f D) := by
  have _ := hf0
  have hVd : DifferentiableOn ℝ V D := hV.differentiableOn one_ne_zero
  have hbound : ∀ x, IsODESolutionOn f D (Set.Ici 0) x → ∀ x₀, x 0 = x₀ → ∀ t, 0 ≤ t →
      Real.sqrt (x t ⬝ᵥ x t) ≤
        Real.sqrt (c₂ / c₁) * Real.exp (-(c₃ / (2 * c₂)) * t) * Real.sqrt (x₀ ⬝ᵥ x₀) := by
    rintro x hx _ rfl t ht
    exact sqrt_dotProduct_le_of_lyapunov_decay hD hVd hc₁ hc₂ hc₃.le hbounds hdecay hx t ht
  set M := max 1 (Real.sqrt (c₂ / c₁))
  have hM : ∀ t : ℝ, ∀ x₀ : Fin n → ℝ,
      Real.sqrt (c₂ / c₁) * Real.exp (-(c₃ / (2 * c₂)) * t) * Real.sqrt (x₀ ⬝ᵥ x₀) ≤
        M * Real.exp (-(c₃ / (2 * c₂)) * t) * Real.sqrt (x₀ ⬝ᵥ x₀) := fun t x₀ => by
    gcongr
    exact le_max_right _ _
  have hμ : 0 < c₃ / (2 * c₂) := by positivity
  obtain ⟨r, δ, hδ, -, -, Ω, -, -, -, hball, htrap⟩ :=
    exists_lyapunov_trap hD h0 hf hV hV0 hVpos hVdot one_pos
  refine ⟨⟨M, c₃ / (2 * c₂), δ, le_max_left _ _, hμ, hδ, fun x₀ hx₀ =>
      ⟨(htrap x₀ (hball x₀ hx₀)).1, fun x hx hx0 t ht =>
        (hbound x hx x₀ hx0 t ht).trans (hM t x₀)⟩⟩,
    ⟨{x | Real.sqrt (x ⬝ᵥ x) < δ},
      (isOpen_lt continuous_sqrt_dotProduct continuous_const).mem_nhds (by simpa using hδ),
      fun x₀ hx₀ => ⟨(htrap x₀ (hball x₀ hx₀)).1, fun x hx hx0 => hbound x hx x₀ hx0⟩⟩, ?_⟩
  rintro rfl
  have hVc : Continuous V := continuousOn_univ.1 hV.continuousOn
  have hglob : ∀ x₀ : Fin n → ℝ, ∃ x, IsODESolutionOn f Set.univ (Set.Ici 0) x ∧ x 0 = x₀ := by
    intro x₀
    have hS : IsCompact {x ∈ (Set.univ : Set (Fin n → ℝ)) | V x ≤ V x₀} :=
      (isCompact_sqrt_dotProduct_le (Real.sqrt (V x₀ / c₁))).of_isClosed_subset
        (isClosed_univ.inter (isClosed_le hVc continuous_const)) fun x hx =>
          Real.sqrt_le_sqrt ((le_div_iff₀ hc₁).2
            (by linarith [(hbounds x (Set.mem_univ _)).1, hx.2]))
    exact exists_isODESolutionOn_of_isCompact_sublevel isOpen_univ hf hVd hVdot hS
      (Set.mem_univ _) le_rfl
  exact ⟨fun x₀ => ⟨hglob x₀, fun x hx hx0 => hbound x hx x₀ hx0⟩,
    ⟨M, c₃ / (2 * c₂), le_max_left _ _, hμ, fun x₀ => ⟨hglob x₀, fun x hx hx0 t ht =>
      (hbound x hx x₀ hx0 t ht).trans (hM t x₀)⟩⟩⟩

/-- Helper (no book label): a compact sublevel set `{x ∈ D | V x ≤ c}` of a function with
`V̇ ≤ 0` on `D` is positively invariant (existence on `[0, ∞)` from the continuation theorem,
`Foundations/ODEContinuation`). -/
theorem isPosInvariantSet_of_isCompact_sublevel {D : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → Fin n → ℝ} {V : (Fin n → ℝ) → ℝ} {c : ℝ} (hD : IsOpen D)
    (hf : LocallyLipschitzOn D f) (hV : DifferentiableOn ℝ V D)
    (hVdot : ∀ x ∈ D, lieDeriv V f x ≤ 0) (hS : IsCompact {x ∈ D | V x ≤ c}) :
    IsPosInvariantSet f D {x ∈ D | V x ≤ c} := by
  refine ⟨fun x hx => hx.1, fun x₀ hx₀ =>
    ⟨exists_isODESolutionOn_of_isCompact_sublevel hD hf hV hVdot hS hx₀.1 hx₀.2,
      fun x hx hx0 t ht => ⟨(hx t (Set.mem_Ici.2 ht)).1, ?_⟩⟩⟩
  have := antitoneOn_comp_of_isODESolutionOn hD hV hVdot hx
    (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
  simp only [hx0] at this
  exact this.trans hx₀.2

end S4

/-! ## From `Stability/LaSalle.lean` -/

section S5

open Set Filter Topology Matrix MeasureTheory intervalIntegral
open scoped Matrix
variable {n : ℕ}

/-- A solution on `[0, ∞)` that stays in a compact `Ω` has an ω-limit point `p ∈ Ω`:
`x(tₖ) → p` along the times `tₖ = φ(k) → ∞`, `φ` strictly increasing. -/
theorem exists_omegaLimit_point {Ω : Set (Fin n → ℝ)} (hΩ : IsCompact Ω) {x : ℝ → Fin n → ℝ}
    (hxΩ : ∀ t, 0 ≤ t → x t ∈ Ω) :
    ∃ p ∈ Ω, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k => x (φ k)) atTop (𝓝 p) :=
  hΩ.tendsto_subseq (x := fun k : ℕ => x k) fun k => hxΩ k (Nat.cast_nonneg k)

/-- **Invariance of ω-limit sets (continuous dependence).** Let `f` be locally Lipschitz on `D`,
`Ω ⊆ D` compact, and `x`, `y` solutions on `[0, ∞)` that stay in `Ω`. If `x(tₖ) → y(0)` with
`tₖ ≥ 0`, then `x(tₖ + s) → y(s)` for every `s ≥ 0`. -/
theorem tendsto_shift_of_solution {f : (Fin n → ℝ) → Fin n → ℝ} {D Ω : Set (Fin n → ℝ)}
    (hf : LocallyLipschitzOn D f) (hΩ : IsCompact Ω) (hΩD : Ω ⊆ D) {x y : ℝ → Fin n → ℝ}
    (hx : IsODESolutionOn f D (Ici 0) x) (hxΩ : ∀ t, 0 ≤ t → x t ∈ Ω)
    (hy : IsODESolutionOn f D (Ici 0) y) (hyΩ : ∀ t, 0 ≤ t → y t ∈ Ω) {u : ℕ → ℝ}
    (hu : ∀ k, 0 ≤ u k) (hconv : Tendsto (fun k => x (u k)) atTop (𝓝 (y 0))) {s : ℝ}
    (hs : 0 ≤ s) : Tendsto (fun k => x (u k + s)) atTop (𝓝 (y s)) := by
  obtain ⟨K, hK⟩ := (hf.mono hΩD).exists_lipschitzOnWith_of_compact hΩ
  have hbound : ∀ k, dist (x (u k + s)) (y s) ≤ dist (x (u k)) (y 0) * Real.exp (K * s) := by
    intro k
    have hd : ∀ t, 0 ≤ t → HasDerivWithinAt (fun r => x (u k + r)) (f (x (u k + t))) (Ici 0) t := by
      intro t ht
      have h1 := (hx (u k + t) (mem_Ici.2 (by linarith [hu k]))).2
      have h2 : HasDerivWithinAt (fun r => u k + r) 1 (Ici 0) t :=
        ((hasDerivAt_id t).const_add (u k)).hasDerivWithinAt
      have h3 := h1.scomp t h2 fun r hr => mem_Ici.2 (by linarith [hu k, mem_Ici.1 hr])
      rw [one_smul] at h3
      exact h3
    have hdy : ∀ t, 0 ≤ t → HasDerivWithinAt y (f (y t)) (Ici 0) t :=
      fun t ht => (hy t (mem_Ici.2 ht)).2
    have := dist_le_of_trajectories_ODE_of_mem (v := fun _ => f) (s := fun _ => Ω) (K := K)
      (a := 0) (b := s) (f := fun r => x (u k + r)) (g := y) (δ := dist (x (u k)) (y 0))
      (fun _ _ => hK)
      (fun t ht => (hd t ht.1).continuousWithinAt.mono Icc_subset_Ici_self)
      (fun t ht => (hd t ht.1).mono (Ici_subset_Ici.2 ht.1))
      (fun t ht => hxΩ _ (by linarith [hu k, ht.1]))
      (fun t ht => (hdy t ht.1).continuousWithinAt.mono Icc_subset_Ici_self)
      (fun t ht => (hdy t ht.1).mono (Ici_subset_Ici.2 ht.1))
      (fun t ht => hyΩ t ht.1) (by simp) s ⟨hs, le_rfl⟩
    simpa using this
  have h0 : Tendsto (fun k => dist (x (u k)) (y 0) * Real.exp (K * s)) atTop (𝓝 0) := by
    simpa using (tendsto_iff_dist_tendsto_zero.1 hconv).mul_const (Real.exp (K * s))
  exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) hbound h0)

/-- **LaSalle's invariance principle.** Let `f` be locally Lipschitz on the open `D`, `V`
continuously differentiable on `D` with `V(0) = 0`, `V > 0` on `D \ {0}` and `V̇ ≤ 0` on `D`, and
suppose that the only solution on `[0, ∞)` with `V̇(x(t)) = 0` for all `t ≥ 0` is `x ≡ 0`. Let
`Ω ⊆ D` be compact and positively invariant. Then every solution on `[0, ∞)` starting in `Ω`
converges to the origin. -/
theorem tendsto_zero_of_invariance {f : (Fin n → ℝ) → Fin n → ℝ} {D : Set (Fin n → ℝ)}
    {V : (Fin n → ℝ) → ℝ} (hD : IsOpen D) (hf : LocallyLipschitzOn D f) (hV : ContDiffOn ℝ 1 V D)
    (hV0 : V 0 = 0) (hVpos : ∀ x ∈ D, x ≠ 0 → 0 < V x)
    (hVdot : ∀ x ∈ D, fderiv ℝ V x (f x) ≤ 0)
    (hZ : ∀ x : ℝ → Fin n → ℝ, IsODESolutionOn f D (Ici 0) x →
      (∀ t, 0 ≤ t → fderiv ℝ V (x t) (f (x t)) = 0) → ∀ t, 0 ≤ t → x t = 0)
    {Ω : Set (Fin n → ℝ)} (hΩ : IsCompact Ω) (hΩD : Ω ⊆ D)
    (hΩinv : ∀ p ∈ Ω, (∃ y, IsODESolutionOn f D (Ici 0) y ∧ y 0 = p) ∧
      ∀ y, IsODESolutionOn f D (Ici 0) y → y 0 = p → ∀ t, 0 ≤ t → y t ∈ Ω)
    {x : ℝ → Fin n → ℝ} (hx : IsODESolutionOn f D (Ici 0) x) (hx0 : x 0 ∈ Ω) :
    Tendsto x atTop (𝓝 0) := by
  have hVd : DifferentiableOn ℝ V D := hV.differentiableOn one_ne_zero
  have hVc : ContinuousOn V D := hV.continuousOn
  have hxΩ : ∀ t, 0 ≤ t → x t ∈ Ω := (hΩinv _ hx0).2 x hx rfl
  have hVnn : ∀ y ∈ D, 0 ≤ V y := fun y hy => by
    rcases eq_or_ne y 0 with rfl | h
    · exact hV0.ge
    · exact (hVpos y hy h).le
  have hanti := antitoneOn_comp_of_isODESolutionOn hD hVd hVdot hx
  -- `V(x(t))` decreases to a limit `c`
  set ψ : ℝ → ℝ := fun t => V (x (max t 0))
  have hψ : Antitone ψ := fun a b hab =>
    hanti (mem_Ici.2 (le_max_right _ _)) (mem_Ici.2 (le_max_right _ _)) (max_le_max hab le_rfl)
  have hbdd : BddBelow (range ψ) :=
    ⟨0, by rintro _ ⟨t, rfl⟩; exact hVnn _ (hΩD (hxΩ _ (le_max_right _ _)))⟩
  set c := ⨅ t, ψ t
  have hc : Tendsto (fun t => V (x t)) atTop (𝓝 c) :=
    (tendsto_atTop_ciInf hψ hbdd).congr' (by
      filter_upwards [eventually_ge_atTop 0] with t ht
      simp [ψ, max_eq_left ht])
  -- an ω-limit point `p` and the solution `y` from it
  obtain ⟨p, hp, φ, hφ, hlim⟩ := exists_omegaLimit_point hΩ hxΩ
  have hu_top : Tendsto (fun k => (φ k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
  obtain ⟨⟨y, hy, hy0⟩, hyinv⟩ := hΩinv p hp
  have hyΩ := hyinv y hy hy0
  -- `V` is constant, equal to `c`, along `y`
  have hVy : ∀ s, 0 ≤ s → V (y s) = c := by
    intro s hs
    have h1 := tendsto_shift_of_solution hf hΩ hΩD hx hxΩ hy hyΩ (u := fun k => (φ k : ℝ))
      (fun k => Nat.cast_nonneg _) (by rw [hy0]; exact hlim) hs
    have h2 := ((hVc.continuousAt (hD.mem_nhds (hΩD (hyΩ s hs)))).tendsto).comp h1
    have h3 := hc.comp (tendsto_atTop_add_const_right _ s hu_top)
    exact tendsto_nhds_unique h2 h3
  have hdot : ∀ s, 0 ≤ s → fderiv ℝ V (y s) (f (y s)) = 0 := by
    intro s hs
    have hd := hasDerivWithinAt_comp_of_isODESolutionOn hD hVd hy (mem_Ici.2 hs)
    have hd0 : HasDerivWithinAt (fun r => V (y r)) 0 (Ici 0) s :=
      (hasDerivWithinAt_const s (Ici (0 : ℝ)) c).congr (fun r hr => hVy r hr) (hVy s hs)
    exact (uniqueDiffOn_Ici 0 s (mem_Ici.2 hs)).eq_deriv _ hd hd0
  have hp0 : p = 0 := by rw [← hy0]; exact hZ y hy hdot 0 le_rfl
  have hc0 : c = 0 := by rw [← hVy 0 le_rfl, hy0, hp0, hV0]
  rw [hc0] at hc
  -- `V(x(t)) → 0` forces `x(t) → 0` on the compact `Ω`
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  set A := Ω ∩ {y | η ≤ ‖y‖}
  have hA : IsCompact A := hΩ.inter_right (isClosed_le continuous_const continuous_norm)
  obtain ⟨m, hm, hmA⟩ := exists_pos_le_of_isCompact hA (hVc.mono fun z hz => hΩD hz.1)
    fun z hz => hVpos z (hΩD hz.1) (by
      rintro rfl
      have := hz.2
      simp only [mem_ofPred_eq, norm_zero] at this
      linarith)
  filter_upwards [hc (Iio_mem_nhds hm), eventually_ge_atTop 0] with t ht ht0
  rw [dist_zero_right]
  by_contra hge
  replace hge : η ≤ ‖x t‖ := le_of_not_gt hge
  exact absurd (hmA _ ⟨hxΩ t ht0, hge⟩) (not_le.2 (mem_Iio.1 ht))

/-- `l09:thm:lasalle` Let `D`, `f` be as in `l09:thm:stable` and `V : D → ℝ` continuously
differentiable and positive definite on `D` with `V̇ ≤ 0` on `D`, and suppose no solution other
than `x ≡ 0` remains for all `t ≥ 0` in `{x ∈ D : V̇(x) = 0}`. Then (i) the origin is
asymptotically stable; (ii) every solution starting in a compact positively invariant
`Ω ⊆ D` converges to the origin, so `Ω` lies in the region of attraction; (iii) if `D = ℝⁿ` and
`V` is radially unbounded, the origin is globally asymptotically stable.
DECISION: "remains for all `t ≥ 0` in the set" is a solution on `[0, ∞)` with `V̇(x(t)) = 0` for
all `t ≥ 0`; "other than `x ≡ 0`": it vanishes for all `t ≥ 0`.
The book states this result without proof (it cites LaSalle's invariance principle); proved here
from `tendsto_zero_of_invariance` (above: ω-limit points and their invariance by
continuous dependence). -/
private theorem lasalle_invariance (D : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → Fin n → ℝ) (V : (Fin n
    → ℝ) → ℝ)
    (hD : IsOpen D) (h0 : (0 : Fin n → ℝ) ∈ D) (hf : LocallyLipschitzOn D f) (hf0 : f 0 = 0)
    (hV : ContDiffOn ℝ 1 V D) (hVpd : IsPositiveDefiniteOn V 0 D) (hVdot : ∀ x ∈ D, lieDeriv V f x
        ≤ 0)
    (hZ : ∀ x : ℝ → Fin n → ℝ, IsODESolutionOn f D (Set.Ici 0) x →
      (∀ t, 0 ≤ t → lieDeriv V f (x t) = 0) → ∀ t, 0 ≤ t → x t = 0) :
    IsAsymptoticallyStable f D ∧
    (∀ Ω : Set (Fin n → ℝ), IsCompact Ω → Ω ⊆ D → IsPosInvariantSet f D Ω →
      (∀ x : ℝ → Fin n → ℝ, IsODESolutionOn f D (Set.Ici 0) x → x 0 ∈ Ω →
        Tendsto x atTop (𝓝 0)) ∧
      Ω ⊆ regionOfAttraction f D) ∧
    (D = Set.univ → IsRadiallyUnbounded V → IsGloballyAsymptoticallyStable f D) := by
  obtain ⟨-, hV0, hVpos⟩ := hVpd
  have hii : ∀ Ω : Set (Fin n → ℝ), IsCompact Ω → Ω ⊆ D → IsPosInvariantSet f D Ω →
      (∀ x : ℝ → Fin n → ℝ, IsODESolutionOn f D (Set.Ici 0) x → x 0 ∈ Ω →
        Tendsto x atTop (𝓝 0)) ∧ Ω ⊆ regionOfAttraction f D := by
    intro Ω hΩ hΩD hinv
    have hconv : ∀ x : ℝ → Fin n → ℝ, IsODESolutionOn f D (Set.Ici 0) x → x 0 ∈ Ω →
        Tendsto x atTop (𝓝 0) := fun x hx hx0 =>
      tendsto_zero_of_invariance hD hf hV hV0 hVpos hVdot hZ hΩ hΩD hinv.2 hx hx0
    exact ⟨hconv, fun x₀ hx₀ => ⟨(hinv.2 x₀ hx₀).1, fun x hx hx0 =>
      hconv x hx (by rw [hx0]; exact hx₀)⟩⟩
  have hAS : IsAsymptoticallyStable f D := by
    refine ⟨isLyapunovStable_of_lyapunov D f V hD h0 hf hf0 hV hV0 hVpos hVdot, ?_⟩
    obtain ⟨r, δ, hδ, -, -, Ω, hΩc, hΩD, -, hball, htrap⟩ :=
      exists_lyapunov_trap hD h0 hf hV hV0 hVpos hVdot one_pos
    refine ⟨δ, hδ, fun x₀ hx₀ => ⟨(htrap x₀ (hball x₀ hx₀)).1, fun x hx hx0 => ?_⟩⟩
    have := tendsto_zero_of_invariance hD hf hV hV0 hVpos hVdot hZ hΩc hΩD htrap hx
      (by rw [hx0]; exact hball x₀ hx₀)
    simpa [Function.comp_def] using (continuous_sqrt_dotProduct.tendsto (0 : Fin n → ℝ)).comp this
  refine ⟨hAS, hii, ?_⟩
  rintro rfl hRU
  refine ⟨hAS, Set.eq_univ_of_forall fun x₀ => ?_⟩
  have hVd : DifferentiableOn ℝ V Set.univ := hV.differentiableOn one_ne_zero
  have hVc : Continuous V := continuousOn_univ.1 hV.continuousOn
  obtain ⟨R, hR⟩ := hRU (V x₀ + 1)
  set S := {x ∈ (Set.univ : Set (Fin n → ℝ)) | V x ≤ V x₀}
  have hS : IsCompact S := (isCompact_sqrt_dotProduct_le R).of_isClosed_subset
    (isClosed_univ.inter (isClosed_le hVc continuous_const)) fun x hx => by
      by_contra h
      have := hR x (le_of_lt (lt_of_not_ge h))
      linarith [hx.2]
  exact (hii S hS (Set.subset_univ _)
    (isPosInvariantSet_of_isCompact_sublevel isOpen_univ hf hVd hVdot hS)).2
      ⟨Set.mem_univ _, le_rfl⟩

end S5

/-! ## The chapter 9 results, one theorem per part

Each theorem below is one part of one of George's results above, stated as he states it and
proved from it. -/

section Parts

open Matrix Filter Topology

variable {n : ℕ}

-- Exponential stability implies asymptotic stability
/-- If the origin of `ẋ = f(x)` on `D` is exponentially stable, it is asymptotically stable. Unlike
ControlLib's `LocallyExponentiallyStable.locallyAsymptoticallyStable`, no global forward
completeness is assumed: existence of solutions is part of exponential stability here.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 9.2. -/
@[blueprint "thm:isAsymptoticallyStable-of-isExponentiallyStable"
  (title := "Exponential stability implies asymptotic stability")
  (latexEnv := "lemma")
  (statement := /-- Let $D \subseteq \mathbb{R}^n$ be open with $0 \in D$, and let
    $f : \mathbb{R}^n \to \mathbb{R}^n$ be locally Lipschitz on $D$ with $f(0) = 0$. If the origin
    of $\dot x = f(x)$ on $D$ is exponentially stable (\cref{def:isExponentiallyStable}), it is
    asymptotically stable (\cref{def:isAsymptoticallyStable}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~9.2.
  -/)
  (proof := /-- With $M$, $\mu$, $\delta_0$ from exponential stability, $\delta =
    \min(\delta_0, \varepsilon / M)$ gives $\lVert x(t)\rVert_2 \le M\lVert x_0\rVert_2 <
    \varepsilon$, so the origin is stable; and $M e^{-\mu t}\lVert x_0\rVert_2 \to 0$ gives
    convergence from the $\delta_0$-ball. -/)]
theorem isAsymptoticallyStable_of_isExponentiallyStable (D : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → Fin n → ℝ) (hD : IsOpen D) (h0 : (0 : Fin n → ℝ) ∈ D)
    (hf : LocallyLipschitzOn D f) (hf0 : f 0 = 0) :
    IsExponentiallyStable f D → IsAsymptoticallyStable f D :=
  (stability_hierarchy D f hD h0 hf hf0).1

-- The derivative along trajectories in coordinates
/-- The derivative of `V` along the trajectories of `ẋ = f(x)` in coordinates:
`V̇(x) = ∑ᵢ (∂V/∂xᵢ)(x) fᵢ(x)` for every `x ∈ D`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 9.7. -/
@[blueprint "thm:lieDeriv-eq-sum"
  (title := "Derivative along trajectories in coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $D \subseteq \mathbb{R}^n$ be open, $f : \mathbb{R}^n \to \mathbb{R}^n$
    locally Lipschitz on $D$ and $V : \mathbb{R}^n \to \mathbb{R}$ continuously differentiable on
    $D$. Then for every $x \in D$ (\cref{def:lieDeriv})
    \[
    \dot V(x) = \sum_{i=1}^n \frac{\partial V}{\partial x_i}(x)\, f_i(x),
    \]
    where $\partial V / \partial x_i$ is the derivative of $V$ in the direction of the $i$-th unit
    vector.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~9.7.
  -/)
  (proof := /-- Write $f(x) = \sum_i f_i(x) e_i$ and use the linearity of the derivative of $V$
    at $x$. -/)]
theorem lieDeriv_eq_sum (D : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → Fin n → ℝ)
    (V : (Fin n → ℝ) → ℝ) (hD : IsOpen D) (hf : LocallyLipschitzOn D f)
    (hV : ContDiffOn ℝ 1 V D) :
    ∀ x ∈ D, lieDeriv V f x = ∑ i, fderiv ℝ V x (Pi.single i 1) * f x i :=
  fun x hx => ((lieDeriv_eq D f V hD hf hV).1 x hx).2.1

-- The derivative along trajectories as a gradient
/-- The derivative of `V` along the trajectories of `ẋ = f(x)` as a dot product with the
gradient: `V̇(x) = ∇V(x) · f(x)` for every `x ∈ D`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 9.7. -/
@[blueprint "thm:lieDeriv-eq-dotProduct"
  (title := "Derivative along trajectories as a gradient")
  (latexEnv := "lemma")
  (statement := /-- Let $D \subseteq \mathbb{R}^n$ be open, $f : \mathbb{R}^n \to \mathbb{R}^n$
    locally Lipschitz on $D$ and $V : \mathbb{R}^n \to \mathbb{R}$ continuously differentiable on
    $D$. Then for every $x \in D$ (\cref{def:lieDeriv})
    \[
    \dot V(x) = \nabla V(x) \cdot f(x),
    \qquad
    \nabla V(x) = \Bigl(\frac{\partial V}{\partial x_1}(x), \dots,
      \frac{\partial V}{\partial x_n}(x)\Bigr).
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~9.7.
  -/)
  (proof := /-- The dot product is the sum of \cref{thm:lieDeriv-eq-sum}. -/)]
theorem lieDeriv_eq_dotProduct (D : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → Fin n → ℝ)
    (V : (Fin n → ℝ) → ℝ) (hD : IsOpen D) (hf : LocallyLipschitzOn D f)
    (hV : ContDiffOn ℝ 1 V D) :
    ∀ x ∈ D, lieDeriv V f x = (fun i => fderiv ℝ V x (Pi.single i 1)) ⬝ᵥ f x :=
  fun x hx => ((lieDeriv_eq D f V hD hf hV).1 x hx).2.2

-- Exponential stability from a quadratic Lyapunov function
/-- Lyapunov's exponential stability theorem: if `c₁‖x‖₂² ≤ V(x) ≤ c₂‖x‖₂²` and
`V̇(x) ≤ -c₃‖x‖₂²` on `D`, the origin is exponentially stable (with solutions from near the origin
existing for all `t ≥ 0`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 9.3. -/
@[blueprint "thm:isExponentiallyStable-of-quadratic-bounds"
  (title := "Exponential stability from a quadratic Lyapunov function")
  (statement := /-- Let $D \subseteq \mathbb{R}^n$ be open with $0 \in D$, let
    $f : \mathbb{R}^n \to \mathbb{R}^n$ be locally Lipschitz on $D$ with $f(0) = 0$, and let
    $V : \mathbb{R}^n \to \mathbb{R}$ be continuously differentiable on $D$ with $V(0) = 0$,
    $V(x) > 0$ on $D \setminus \{0\}$ and $\dot V \le 0$ on $D$ (\cref{def:lieDeriv}). Suppose
    $c_1, c_2, c_3 > 0$ and, for all $x \in D$,
    \[
    c_1\lVert x\rVert_2^2 \le V(x) \le c_2\lVert x\rVert_2^2,
    \qquad
    \dot V(x) \le -c_3\lVert x\rVert_2^2 .
    \]
    Then the origin is exponentially stable (\cref{def:isExponentiallyStable}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~9.3.
  -/)
  (proof := /-- Solutions from a small ball exist for all $t \ge 0$ by
    \cref{thm:isLyapunovStable-of-lyapunov}. Along them $\dot V \le -(c_3/c_2) V$, so
    $V(x(t)) \le e^{-(c_3/c_2)t} V(x(0))$, and the quadratic bounds turn this into
    $\lVert x(t)\rVert_2 \le \sqrt{c_2/c_1}\, e^{-(c_3/(2c_2))t}\lVert x(0)\rVert_2$. -/)]
theorem isExponentiallyStable_of_quadratic_bounds (D : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → Fin n → ℝ) (V : (Fin n → ℝ) → ℝ) (hD : IsOpen D)
    (h0 : (0 : Fin n → ℝ) ∈ D) (hf : LocallyLipschitzOn D f) (hf0 : f 0 = 0)
    (hV : ContDiffOn ℝ 1 V D) (hV0 : V 0 = 0) (hVpos : ∀ x ∈ D, x ≠ 0 → 0 < V x)
    (hVdot : ∀ x ∈ D, lieDeriv V f x ≤ 0) (c₁ c₂ c₃ : ℝ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hc₃ : 0 < c₃) (hbounds : ∀ x ∈ D, c₁ * (x ⬝ᵥ x) ≤ V x ∧ V x ≤ c₂ * (x ⬝ᵥ x))
    (hdecay : ∀ x ∈ D, lieDeriv V f x ≤ -c₃ * (x ⬝ᵥ x)) :
    IsExponentiallyStable f D :=
  (isExponentiallyStable_of_lyapunov D f V hD h0 hf hf0 hV hV0 hVpos hVdot c₁ c₂ c₃ hc₁ hc₂ hc₃
    hbounds hdecay).1

-- The explicit exponential bound near the origin
/-- Under the hypotheses of Lyapunov's exponential stability theorem, every solution starting in
some neighbourhood of the origin obeys the explicit bound
`‖x(t)‖₂ ≤ √(c₂/c₁) e^{-(c₃/(2c₂))t} ‖x(0)‖₂` for all `t ≥ 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 9.3. -/
@[blueprint "thm:exists-nhds-sqrt-dotProduct-le-of-quadratic-bounds"
  (title := "The explicit exponential bound")
  (statement := /-- Under the hypotheses of \cref{thm:isExponentiallyStable-of-quadratic-bounds},
    there is a neighbourhood $U$ of the origin such that for every $x_0 \in U$, every solution $x$
    on $[0, \infty)$ in $D$ (\cref{def:isODESolutionOn}) with $x(0) = x_0$ satisfies
    \[
    \lVert x(t)\rVert_2 \le \sqrt{\frac{c_2}{c_1}}\, e^{-\frac{c_3}{2c_2} t}\lVert x_0\rVert_2
    \qquad \text{for all } t \ge 0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~9.3.
  -/)
  (proof := /-- As in \cref{thm:isExponentiallyStable-of-quadratic-bounds}: take for $U$ a ball
    whose solutions stay in $D$, and compare $V(x(t))$ with $e^{-(c_3/c_2)t}V(x_0)$. -/)]
theorem exists_nhds_sqrt_dotProduct_le_of_quadratic_bounds (D : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → Fin n → ℝ) (V : (Fin n → ℝ) → ℝ) (hD : IsOpen D)
    (h0 : (0 : Fin n → ℝ) ∈ D) (hf : LocallyLipschitzOn D f) (hf0 : f 0 = 0)
    (hV : ContDiffOn ℝ 1 V D) (hV0 : V 0 = 0) (hVpos : ∀ x ∈ D, x ≠ 0 → 0 < V x)
    (hVdot : ∀ x ∈ D, lieDeriv V f x ≤ 0) (c₁ c₂ c₃ : ℝ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hc₃ : 0 < c₃) (hbounds : ∀ x ∈ D, c₁ * (x ⬝ᵥ x) ≤ V x ∧ V x ≤ c₂ * (x ⬝ᵥ x))
    (hdecay : ∀ x ∈ D, lieDeriv V f x ≤ -c₃ * (x ⬝ᵥ x)) :
    ∃ U ∈ 𝓝 (0 : Fin n → ℝ), ∀ x₀ ∈ U,
      ∀ x, IsODESolutionOn f D (Set.Ici 0) x → x 0 = x₀ → ∀ t, 0 ≤ t →
        Real.sqrt (x t ⬝ᵥ x t) ≤
          Real.sqrt (c₂ / c₁) * Real.exp (-(c₃ / (2 * c₂)) * t) * Real.sqrt (x₀ ⬝ᵥ x₀) := by
  obtain ⟨U, hU, h⟩ := (isExponentiallyStable_of_lyapunov D f V hD h0 hf hf0 hV hV0 hVpos hVdot
    c₁ c₂ c₃ hc₁ hc₂ hc₃ hbounds hdecay).2.1
  exact ⟨U, hU, fun x₀ hx₀ => (h x₀ hx₀).2⟩

-- The explicit exponential bound on all of ℝⁿ
/-- Under the hypotheses of Lyapunov's exponential stability theorem with `D = ℝⁿ`, every
solution obeys `‖x(t)‖₂ ≤ √(c₂/c₁) e^{-(c₃/(2c₂))t} ‖x(0)‖₂` for all `t ≥ 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 9.3. -/
@[blueprint "thm:sqrt-dotProduct-le-of-quadratic-bounds-univ"
  (title := "The explicit exponential bound, global case")
  (statement := /-- Under the hypotheses of \cref{thm:isExponentiallyStable-of-quadratic-bounds},
    if $D = \mathbb{R}^n$ then for every $x_0 \in \mathbb{R}^n$, every solution $x$ on
    $[0, \infty)$ (\cref{def:isODESolutionOn}) with $x(0) = x_0$ satisfies
    \[
    \lVert x(t)\rVert_2 \le \sqrt{\frac{c_2}{c_1}}\, e^{-\frac{c_3}{2c_2} t}\lVert x_0\rVert_2
    \qquad \text{for all } t \ge 0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~9.3.
  -/)
  (proof := /-- With $D = \mathbb{R}^n$ no solution can leave $D$, and the comparison of
    \cref{thm:exists-nhds-sqrt-dotProduct-le-of-quadratic-bounds} applies from every $x_0$. -/)]
theorem sqrt_dotProduct_le_of_quadratic_bounds_univ (D : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → Fin n → ℝ) (V : (Fin n → ℝ) → ℝ) (hD : IsOpen D)
    (h0 : (0 : Fin n → ℝ) ∈ D) (hf : LocallyLipschitzOn D f) (hf0 : f 0 = 0)
    (hV : ContDiffOn ℝ 1 V D) (hV0 : V 0 = 0) (hVpos : ∀ x ∈ D, x ≠ 0 → 0 < V x)
    (hVdot : ∀ x ∈ D, lieDeriv V f x ≤ 0) (c₁ c₂ c₃ : ℝ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hc₃ : 0 < c₃) (hbounds : ∀ x ∈ D, c₁ * (x ⬝ᵥ x) ≤ V x ∧ V x ≤ c₂ * (x ⬝ᵥ x))
    (hdecay : ∀ x ∈ D, lieDeriv V f x ≤ -c₃ * (x ⬝ᵥ x)) (hDu : D = Set.univ) :
    ∀ x₀ : Fin n → ℝ, ∀ x, IsODESolutionOn f D (Set.Ici 0) x → x 0 = x₀ → ∀ t, 0 ≤ t →
      Real.sqrt (x t ⬝ᵥ x t) ≤
        Real.sqrt (c₂ / c₁) * Real.exp (-(c₃ / (2 * c₂)) * t) * Real.sqrt (x₀ ⬝ᵥ x₀) :=
  fun x₀ => (((isExponentiallyStable_of_lyapunov D f V hD h0 hf hf0 hV hV0 hVpos hVdot c₁ c₂ c₃
    hc₁ hc₂ hc₃ hbounds hdecay).2.2 hDu).1 x₀).2

-- Global exponential stability from a quadratic Lyapunov function
/-- Under the hypotheses of Lyapunov's exponential stability theorem with `D = ℝⁿ`, the origin is
globally exponentially stable (with solutions from every initial state existing for all
`t ≥ 0`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 9.3. -/
@[blueprint "thm:isGloballyExponentiallyStable-of-quadratic-bounds"
  (title := "Global exponential stability from a quadratic Lyapunov function")
  (statement := /-- Under the hypotheses of \cref{thm:isExponentiallyStable-of-quadratic-bounds},
    if $D = \mathbb{R}^n$ then the origin is globally exponentially stable
    (\cref{def:isGloballyExponentiallyStable}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~9.3.
  -/)
  (proof := /-- Sublevel sets of $V$ are compact by the lower quadratic bound, so solutions exist
    for all $t \ge 0$ from every $x_0$; the bound of
    \cref{thm:sqrt-dotProduct-le-of-quadratic-bounds-univ} gives $M = \sqrt{c_2/c_1}$ and
    $\mu = c_3/(2c_2)$. -/)]
theorem isGloballyExponentiallyStable_of_quadratic_bounds (D : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → Fin n → ℝ) (V : (Fin n → ℝ) → ℝ) (hD : IsOpen D)
    (h0 : (0 : Fin n → ℝ) ∈ D) (hf : LocallyLipschitzOn D f) (hf0 : f 0 = 0)
    (hV : ContDiffOn ℝ 1 V D) (hV0 : V 0 = 0) (hVpos : ∀ x ∈ D, x ≠ 0 → 0 < V x)
    (hVdot : ∀ x ∈ D, lieDeriv V f x ≤ 0) (c₁ c₂ c₃ : ℝ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hc₃ : 0 < c₃) (hbounds : ∀ x ∈ D, c₁ * (x ⬝ᵥ x) ≤ V x ∧ V x ≤ c₂ * (x ⬝ᵥ x))
    (hdecay : ∀ x ∈ D, lieDeriv V f x ≤ -c₃ * (x ⬝ᵥ x)) (hDu : D = Set.univ) :
    IsGloballyExponentiallyStable f D :=
  ((isExponentiallyStable_of_lyapunov D f V hD h0 hf hf0 hV hV0 hVpos hVdot c₁ c₂ c₃ hc₁ hc₂ hc₃
    hbounds hdecay).2.2 hDu).2

-- LaSalle: asymptotic stability
/-- LaSalle's invariance principle, part (i): if `V` is positive definite on `D` with `V̇ ≤ 0`, and
no solution other than `x ≡ 0` stays in `{V̇ = 0}` for all `t ≥ 0`, the origin is asymptotically
stable.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 9.4. -/
@[blueprint "thm:isAsymptoticallyStable-of-lasalle"
  (title := "LaSalle's invariance principle: asymptotic stability")
  (statement := /-- Let $D \subseteq \mathbb{R}^n$ be open with $0 \in D$, let
    $f : \mathbb{R}^n \to \mathbb{R}^n$ be locally Lipschitz on $D$ with $f(0) = 0$, and let
    $V : \mathbb{R}^n \to \mathbb{R}$ be continuously differentiable and positive definite on $D$
    (\cref{def:isPositiveDefiniteOn}) with $\dot V(x) \le 0$ for all $x \in D$
    (\cref{def:lieDeriv}). Suppose every solution $x$ on $[0, \infty)$ in $D$
    (\cref{def:isODESolutionOn}) with $\dot V(x(t)) = 0$ for all $t \ge 0$ is $x(t) = 0$ for all
    $t \ge 0$. Then the origin is asymptotically stable (\cref{def:isAsymptoticallyStable}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~9.4.
  -/)
  (proof := /-- The origin is stable by \cref{thm:isLyapunovStable-of-lyapunov}. A small sublevel
    set of $V$ is compact and positively invariant; along a solution in it $V$ decreases to a
    limit $c$, the $\omega$-limit set is nonempty, invariant and lies in $\{\dot V = 0\} \cap
    \{V = c\}$, so by hypothesis it is $\{0\}$ and the solution converges to the origin. -/)]
theorem isAsymptoticallyStable_of_lasalle (D : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → Fin n → ℝ)
    (V : (Fin n → ℝ) → ℝ) (hD : IsOpen D) (h0 : (0 : Fin n → ℝ) ∈ D)
    (hf : LocallyLipschitzOn D f) (hf0 : f 0 = 0) (hV : ContDiffOn ℝ 1 V D)
    (hVpd : IsPositiveDefiniteOn V 0 D) (hVdot : ∀ x ∈ D, lieDeriv V f x ≤ 0)
    (hZ : ∀ x : ℝ → Fin n → ℝ, IsODESolutionOn f D (Set.Ici 0) x →
      (∀ t, 0 ≤ t → lieDeriv V f (x t) = 0) → ∀ t, 0 ≤ t → x t = 0) :
    IsAsymptoticallyStable f D :=
  (lasalle_invariance D f V hD h0 hf hf0 hV hVpd hVdot hZ).1

-- LaSalle: convergence from a compact positively invariant set
/-- LaSalle's invariance principle, part (ii): under the hypotheses of part (i), every solution
starting in a compact positively invariant set `Ω ⊆ D` converges to the origin.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 9.4. -/
@[blueprint "thm:tendsto-zero-of-lasalle"
  (title := "LaSalle's invariance principle: convergence")
  (statement := /-- Under the hypotheses of \cref{thm:isAsymptoticallyStable-of-lasalle}, let
    $\Omega \subseteq D$ be compact and positively invariant (\cref{def:isPosInvariantSet}). Then
    every solution $x$ on $[0, \infty)$ in $D$ (\cref{def:isODESolutionOn}) with $x(0) \in \Omega$
    converges to the origin.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~9.4.
  -/)
  (proof := /-- The solution stays in $\Omega$, so its $\omega$-limit set is nonempty, compact and
    invariant, and $V$ is constant on it; it therefore lies in $\{\dot V = 0\}$, and by hypothesis
    it is $\{0\}$. -/)]
theorem tendsto_zero_of_lasalle (D : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → Fin n → ℝ)
    (V : (Fin n → ℝ) → ℝ) (hD : IsOpen D) (h0 : (0 : Fin n → ℝ) ∈ D)
    (hf : LocallyLipschitzOn D f) (hf0 : f 0 = 0) (hV : ContDiffOn ℝ 1 V D)
    (hVpd : IsPositiveDefiniteOn V 0 D) (hVdot : ∀ x ∈ D, lieDeriv V f x ≤ 0)
    (hZ : ∀ x : ℝ → Fin n → ℝ, IsODESolutionOn f D (Set.Ici 0) x →
      (∀ t, 0 ≤ t → lieDeriv V f (x t) = 0) → ∀ t, 0 ≤ t → x t = 0)
    (Ω : Set (Fin n → ℝ)) (hΩ : IsCompact Ω) (hΩD : Ω ⊆ D) (hΩinv : IsPosInvariantSet f D Ω) :
    ∀ x : ℝ → Fin n → ℝ, IsODESolutionOn f D (Set.Ici 0) x → x 0 ∈ Ω →
      Tendsto x atTop (𝓝 0) :=
  ((lasalle_invariance D f V hD h0 hf hf0 hV hVpd hVdot hZ).2.1 Ω hΩ hΩD hΩinv).1

-- LaSalle: compact positively invariant sets lie in the region of attraction
/-- LaSalle's invariance principle, part (ii): under the hypotheses of part (i), every compact
positively invariant set `Ω ⊆ D` lies in the region of attraction of the origin.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 9.4. -/
@[blueprint "thm:subset-regionOfAttraction-of-lasalle"
  (title := "LaSalle's invariance principle: region of attraction")
  (statement := /-- Under the hypotheses of \cref{thm:isAsymptoticallyStable-of-lasalle}, every
    compact positively invariant set $\Omega \subseteq D$ (\cref{def:isPosInvariantSet}) lies in
    the region of attraction of the origin (\cref{def:regionOfAttraction}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~9.4.
  -/)
  (proof := /-- From $x_0 \in \Omega$ a solution exists for all $t \ge 0$ by positive invariance,
    and every such solution converges to the origin by \cref{thm:tendsto-zero-of-lasalle}. -/)]
theorem subset_regionOfAttraction_of_lasalle (D : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → Fin n → ℝ)
    (V : (Fin n → ℝ) → ℝ) (hD : IsOpen D) (h0 : (0 : Fin n → ℝ) ∈ D)
    (hf : LocallyLipschitzOn D f) (hf0 : f 0 = 0) (hV : ContDiffOn ℝ 1 V D)
    (hVpd : IsPositiveDefiniteOn V 0 D) (hVdot : ∀ x ∈ D, lieDeriv V f x ≤ 0)
    (hZ : ∀ x : ℝ → Fin n → ℝ, IsODESolutionOn f D (Set.Ici 0) x →
      (∀ t, 0 ≤ t → lieDeriv V f (x t) = 0) → ∀ t, 0 ≤ t → x t = 0)
    (Ω : Set (Fin n → ℝ)) (hΩ : IsCompact Ω) (hΩD : Ω ⊆ D) (hΩinv : IsPosInvariantSet f D Ω) :
    Ω ⊆ regionOfAttraction f D :=
  ((lasalle_invariance D f V hD h0 hf hf0 hV hVpd hVdot hZ).2.1 Ω hΩ hΩD hΩinv).2

-- LaSalle: global asymptotic stability
/-- LaSalle's invariance principle, part (iii): under the hypotheses of part (i), if `D = ℝⁿ` and
`V` is radially unbounded, the origin is globally asymptotically stable. Unlike ControlLib's
`globallyAsymptoticallyStable_of_lasalle`, `f` need only be locally Lipschitz.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 9.4. -/
@[blueprint "thm:isGloballyAsymptoticallyStable-of-lasalle"
  (title := "LaSalle's invariance principle: global asymptotic stability")
  (statement := /-- Under the hypotheses of \cref{thm:isAsymptoticallyStable-of-lasalle}, if
    $D = \mathbb{R}^n$ and $V$ is radially unbounded (\cref{def:isRadiallyUnbounded}), then the
    origin is globally asymptotically stable (\cref{def:isGloballyAsymptoticallyStable}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~9.4.
  -/)
  (proof := /-- Every sublevel set $\{V \le c\}$ is compact because $V$ is radially unbounded,
    and positively invariant because $\dot V \le 0$. Every $x_0$ lies in one of them, so
    \cref{thm:subset-regionOfAttraction-of-lasalle} puts every $x_0$ in the region of
    attraction. -/)]
theorem isGloballyAsymptoticallyStable_of_lasalle (D : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → Fin n → ℝ) (V : (Fin n → ℝ) → ℝ) (hD : IsOpen D)
    (h0 : (0 : Fin n → ℝ) ∈ D) (hf : LocallyLipschitzOn D f) (hf0 : f 0 = 0)
    (hV : ContDiffOn ℝ 1 V D) (hVpd : IsPositiveDefiniteOn V 0 D)
    (hVdot : ∀ x ∈ D, lieDeriv V f x ≤ 0)
    (hZ : ∀ x : ℝ → Fin n → ℝ, IsODESolutionOn f D (Set.Ici 0) x →
      (∀ t, 0 ≤ t → lieDeriv V f (x t) = 0) → ∀ t, 0 ≤ t → x t = 0)
    (hDu : D = Set.univ) (hVru : IsRadiallyUnbounded V) :
    IsGloballyAsymptoticallyStable f D :=
  (lasalle_invariance D f V hD h0 hf hf0 hV hVpd hVdot hZ).2.2 hDu hVru

end Parts

end LinearSystems
