/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas, Anand Gokhale
-/
module

public import ControlLib.Analysis.PositiveDefinite
public import ControlLib.Analysis.SublevelSet
public import ControlLib.Contraction.Norms.Defs
public import ControlLib.LinearSystems.LTVSolutions
public import ControlLib.LinearSystems.Stability.Continuous.LyapunovLTI
public import ControlLib.Stability.Continuous.LaSalle
public import ControlLib.Stability.Continuous.LyapunovTheorems
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Architect

/-!
# Lyapunov stability of autonomous systems

Chapter 9 of Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*: stability,
asymptotic and exponential stability of the origin of `ẋ = f(x)` with `f` locally Lipschitz on an
open domain `D`; the stability hierarchy and why it is strict; the derivative along trajectories;
Lyapunov's stability and exponential stability theorems; LaSalle's invariance principle.

The statements are George Pappas's, for a system `s : ContinuousSystem (Fin n → ℝ) Unit Y` with
state equation `ẋ = f(x)`. Trajectories and stability are those of the library
(`ContinuousSystem.IsTrajectoryOn`, `ContinuousSystem.Stable`, …). The existence of solutions for
all `t ≥ 0` is not part of stability: near a stable origin it is
`ContinuousSystem.Stable.exists_isForwardCompleteOn_ball`, and under a Lyapunov function with
compact sublevel sets it is `isForwardComplete_of_hasCompactSublevelsOn`.
-/

@[expose] public section

namespace LinearSystems

/-! ## A differential inequality -/

section Gronwall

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

end Gronwall

/-! ## Local existence and uniqueness for a field on a normed space -/

section LocalExistence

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

end LocalExistence

/-! ## The derivative along trajectories -/

open Set Metric Filter Topology Matrix VectorNorm

section Lyapunov

variable {n : ℕ} {Y : Type*} {s : ContinuousSystem (Fin n → ℝ) Unit Y}
  {f : (Fin n → ℝ) → Fin n → ℝ} {D : Set (Fin n → ℝ)} {V : (Fin n → ℝ) → ℝ}

/-- `V : ℝⁿ → ℝ` is radially unbounded: `V(x) → ∞` as `‖x‖₂ → ∞`, i.e. for every `M` there is `R`
with `V(x) ≥ M` whenever `‖x‖₂ ≥ R`. -/
@[blueprint "def:isRadiallyUnbounded"
  (title := "Radially unbounded function")
  (statement := /-- A function $V : \mathbb{R}^n \to \mathbb{R}$ is \emph{radially unbounded} if
    for every $M \in \mathbb{R}$ there is $R \in \mathbb{R}$ with $V(x) \ge M$ whenever
    $\lVert x\rVert_2 \ge R$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~9.6.
  -/)]
def IsRadiallyUnbounded (V : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ M : ℝ, ∃ R : ℝ, ∀ x : Fin n → ℝ, R ≤ lpNorm ℝ 2 x → M ≤ V x

/-- The derivative of `V` along the trajectories of `ẋ = f(x)`,
`V̇(x) = (∂V/∂x)(x) f(x) = ∇V(x) · f(x)`: the Fréchet derivative of `V` at `x` applied to `f(x)`.
It is `0` where `V` is not differentiable. -/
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

/-- The derivative of `V` along the trajectories of `ẋ = f(x)` in coordinates:
`V̇(x) = ∑ᵢ (∂V/∂xᵢ)(x) fᵢ(x)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 9.7. -/
@[blueprint "thm:lieDeriv-eq-sum"
  (title := "Derivative along trajectories in coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $f : \mathbb{R}^n \to \mathbb{R}^n$, $V : \mathbb{R}^n \to \mathbb{R}$ and
    $x \in \mathbb{R}^n$. Then (\cref{def:lieDeriv})
    \[
    \dot V(x) = \sum_{i=1}^n \frac{\partial V}{\partial x_i}(x)\, f_i(x),
    \]
    where $\partial V / \partial x_i$ is the derivative of $V$ at $x$ applied to the $i$-th unit
    vector.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~9.7.
  -/)
  (proof := /-- Write $f(x) = \sum_i f_i(x) e_i$ and use the linearity of the derivative of $V$
    at $x$. -/)]
theorem lieDeriv_eq_sum (V : (Fin n → ℝ) → ℝ) (f : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ) :
    lieDeriv V f x = ∑ i, fderiv ℝ V x (Pi.single i 1) * f x i := by
  calc fderiv ℝ V x (f x)
      = fderiv ℝ V x (∑ i, f x i • Pi.single i 1) := by rw [← pi_eq_sum_univ' (f x)]
    _ = ∑ i, fderiv ℝ V x (Pi.single i 1) * f x i := by
        simp only [map_sum, map_smul, smul_eq_mul, mul_comm]

/-- The derivative of `V` along the trajectories of `ẋ = f(x)` as a dot product with the
gradient: `V̇(x) = ∇V(x) · f(x)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 9.7. -/
@[blueprint "thm:lieDeriv-eq-dotProduct"
  (title := "Derivative along trajectories as a gradient")
  (latexEnv := "lemma")
  (statement := /-- Let $f : \mathbb{R}^n \to \mathbb{R}^n$, $V : \mathbb{R}^n \to \mathbb{R}$ and
    $x \in \mathbb{R}^n$. Then (\cref{def:lieDeriv})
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
theorem lieDeriv_eq_dotProduct (V : (Fin n → ℝ) → ℝ) (f : (Fin n → ℝ) → Fin n → ℝ)
    (x : Fin n → ℝ) :
    lieDeriv V f x = (fun i => fderiv ℝ V x (Pi.single i 1)) ⬝ᵥ f x :=
  lieDeriv_eq_sum V f x

/-- Along every trajectory `x` of `ẋ = f(x)` in the open set `D`, with `f` continuous and `V`
differentiable on `D`, the derivative of `t ↦ V(x(t))` is `V̇(x(t))`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 9.7. -/
@[blueprint "thm:hasDerivWithinAt-comp-of-isTrajectoryOn"
  (title := "The derivative along a trajectory")
  (latexEnv := "lemma")
  (statement := /-- Let $D \subseteq \mathbb{R}^n$ be open, $f : \mathbb{R}^n \to \mathbb{R}^n$
    continuous on $D$ and $V : \mathbb{R}^n \to \mathbb{R}$ differentiable on $D$. Along every
    trajectory $x$ of $\dot x = f(x)$ (\cref{def:continuousSystem-isTrajectoryOn}) on an interval
    $I$ with values in $D$,
    \[
    \frac{d}{dt} V(x(t)) = \dot V(x(t)) \qquad \text{for all } t \in I
    \]
    (\cref{def:lieDeriv}; one-sided derivative at an endpoint of $I$).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~9.7.
  -/)
  (proof := /-- Since $f$ is continuous along $x$, the trajectory is differentiable with
    $\dot x(t) = f(x(t))$ (\cref{lem:continuousSystem-isTrajectoryOn-hasDerivWithinAt}); apply the
    chain rule. -/)]
theorem hasDerivWithinAt_comp_of_isTrajectoryOn (hF : ∀ t x, s.F t x () = f x) (hD : IsOpen D)
    (hf : ContinuousOn f D) (hV : DifferentiableOn ℝ V D) {I : Set ℝ} (hI : I.OrdConnected)
    {x : ℝ → Fin n → ℝ} (hx : s.IsTrajectoryOn (fun _ => ()) x I) (hxD : MapsTo x I D) {t : ℝ}
    (ht : t ∈ I) :
    HasDerivWithinAt (fun τ => V (x τ)) (lieDeriv V f (x t)) I t := by
  have hfx : ContinuousWithinAt (fun τ => s.F τ (x τ) ()) I t := by
    simpa only [hF, Function.comp_def] using (hf.comp (hx.continuousOn hI) hxD) t ht
  have hd : HasDerivWithinAt x (f (x t)) I t := by
    simpa only [ContinuousSystem.vectorField_apply, hF] using hx.hasDerivWithinAt hI ht hfx
  exact (hV.differentiableAt (hD.mem_nhds (hxD ht))).hasFDerivAt.comp_hasDerivWithinAt t hd

/-- A continuously differentiable function on an open set is locally Lipschitz there. -/
private theorem locallyLipschitzOn_of_contDiffOn_isOpen (hD : IsOpen D)
    (hV : ContDiffOn ℝ 1 V D) : LocallyLipschitzOn D V :=
  locallyLipschitzOn_of_contDiffAt fun _ hy => hV.contDiffAt (hD.mem_nhds hy)

/-- Along every trajectory of `ẋ = f(x)` on `[a, b]` in the open set `D`, a function `V`
continuously differentiable on `D` with `V̇ ≤ 0` on `D` is nonincreasing. -/
@[blueprint "lem:antitoneOn-comp-of-isTrajectoryOn"
  (title := "A Lyapunov function does not increase along trajectories")
  (latexEnv := "lemma")
  (statement := /-- Let $D \subseteq \mathbb{R}^n$ be open and $V : \mathbb{R}^n \to \mathbb{R}$
    continuously differentiable on $D$ with $\dot V \le 0$ on $D$ (\cref{def:lieDeriv}). Then
    $t \mapsto V(x(t))$ is nonincreasing on $[a, b]$ for every trajectory $x$ of $\dot x = f(x)$
    (\cref{def:continuousSystem-isTrajectoryOn}) on $[a, b]$ with values in $D$. -/)
  (proof := /-- \cref{lem:continuousSystem-isTrajectoryOn-antitoneOn-of-fderiv-nonpos}: a
    continuously differentiable function is locally Lipschitz. -/)]
theorem antitoneOn_comp_of_isTrajectoryOn (hF : ∀ t x, s.F t x () = f x) (hD : IsOpen D)
    (hV : ContDiffOn ℝ 1 V D) (hVdot : ∀ x ∈ D, lieDeriv V f x ≤ 0) {a b : ℝ}
    {x : ℝ → Fin n → ℝ} (hx : s.IsTrajectoryOn (fun _ => ()) x (Icc a b))
    (hxD : ∀ t ∈ Icc a b, x t ∈ D) : AntitoneOn (fun t => V (x t)) (Icc a b) :=
  hx.antitoneOn_of_fderiv_nonpos (locallyLipschitzOn_of_contDiffOn_isOpen hD hV) hxD
    (.of_forall fun t ht => (hV.differentiableOn one_ne_zero).differentiableAt
      (hD.mem_nhds (hxD t (Ioo_subset_Icc_self ht))))
    (.of_forall fun t ht => by
      simpa only [ContinuousSystem.vectorField_apply, hF, lieDeriv] using
        hVdot _ (hxD t (Ioo_subset_Icc_self ht)))

/-! ## Sublevel sets of a Lyapunov function -/

/-- If `V̇ ≤ 0` on the open set `D`, a trajectory of `ẋ = f(x)` that starts in the sublevel set
`{x ∈ D | V x ≤ c}` stays in it as long as it stays in `D`. -/
@[blueprint "lem:isForwardInvariantWithin-sublevel"
  (title := "Sublevel sets of a Lyapunov function are invariant")
  (latexEnv := "lemma")
  (statement := /-- Let $D \subseteq \mathbb{R}^n$ be open and $V : \mathbb{R}^n \to \mathbb{R}$
    continuously differentiable on $D$ with $\dot V \le 0$ on $D$ (\cref{def:lieDeriv}). For every
    $c$, the set $\{x \in D : V(x) \le c\}$ is forward invariant within $D$
    (\cref{def:continuousSystem-isForwardInvariantWithin}) for $\dot x = f(x)$. -/)
  (proof := /-- $V$ does not increase along a trajectory in $D$
    (\cref{lem:antitoneOn-comp-of-isTrajectoryOn}). -/)]
theorem isForwardInvariantWithin_sublevel (hF : ∀ t x, s.F t x () = f x) (hD : IsOpen D)
    (hV : ContDiffOn ℝ 1 V D) (hVdot : ∀ x ∈ D, lieDeriv V f x ≤ 0) (c : ℝ) :
    s.IsForwardInvariantWithin (fun _ => ()) D {x ∈ D | V x ≤ c} :=
  fun _ _ _ hx hx₀ hxD t ht => ⟨hxD t ht, (antitoneOn_comp_of_isTrajectoryOn hF hD hV hVdot hx hxD
    (left_mem_Icc.2 (ht.1.trans ht.2)) ht ht.1).trans hx₀.2⟩

/-- **Existence from a compact sublevel set.** Let `f` be locally Lipschitz on the open set `D` and
`V̇ ≤ 0` on `D`, and suppose `{x ∈ D | V x ≤ c}` is compact. Then every trajectory of `ẋ = f(x)`
that starts in this set extends to all future times. -/
@[blueprint "thm:isForwardCompleteOn-sublevel"
  (title := "Existence from a compact sublevel set")
  (statement := /-- Let $D \subseteq \mathbb{R}^n$ be open, $f : \mathbb{R}^n \to \mathbb{R}^n$
    locally Lipschitz on $D$ and $V : \mathbb{R}^n \to \mathbb{R}$ continuously differentiable on
    $D$ with $\dot V \le 0$ on $D$ (\cref{def:lieDeriv}). If $\{x \in D : V(x) \le c\}$ is
    compact, then $\dot x = f(x)$ is forward complete from this set at every initial time
    (\cref{def:continuousSystem-isForwardCompleteOn}). -/)
  (proof := /-- The set is forward invariant within $D$
    (\cref{lem:isForwardInvariantWithin-sublevel}), and a trajectory confined to a compact subset
    of $D$ extends (\cref{thm:continuousSystem-isForwardCompleteOn-of-mapsTo-isCompact}). -/)]
theorem isForwardCompleteOn_sublevel (hF : ∀ t x, s.F t x () = f x) (hD : IsOpen D)
    (hf : LocallyLipschitzOn D f) (hV : ContDiffOn ℝ 1 V D) (hVdot : ∀ x ∈ D, lieDeriv V f x ≤ 0)
    {c : ℝ} (hS : IsCompact {x ∈ D | V x ≤ c}) (t₀ : ℝ) :
    s.IsForwardCompleteOn (fun _ => ()) t₀ {x ∈ D | V x ≤ c} :=
  s.isForwardCompleteOn_of_mapsTo_isCompact hF hD hf hS (fun _ hx => hx.1) subset_rfl
    fun t₁ x hx hx₀ hxD => isForwardInvariantWithin_sublevel hF hD hV hVdot c t₀ t₁ x hx hx₀ hxD

/-- Let `f` be locally Lipschitz on `ℝⁿ` and `V̇ ≤ 0` on `ℝⁿ`, with all sublevel sets of `V`
compact. Then every trajectory of `ẋ = f(x)` extends to all future times. -/
@[blueprint "thm:isForwardComplete-of-hasCompactSublevelsOn"
  (title := "Forward completeness from a proper Lyapunov function")
  (statement := /-- Let $f : \mathbb{R}^n \to \mathbb{R}^n$ be locally Lipschitz and
    $V : \mathbb{R}^n \to \mathbb{R}$ continuously differentiable with $\dot V \le 0$
    (\cref{def:lieDeriv}) and compact sublevel sets
    (\cref{ctds:sec:sets+functions:proper}). Then $\dot x = f(x)$ is forward complete
    (\cref{def:continuousSystem-isForwardComplete}). -/)
  (proof := /-- Every initial state $p$ lies in the compact sublevel set $\{V \le V(p)\}$; apply
    \cref{thm:isForwardCompleteOn-sublevel}. -/)]
theorem isForwardComplete_of_hasCompactSublevelsOn (hF : ∀ t x, s.F t x () = f x)
    (hf : LocallyLipschitz f) (hV : ContDiff ℝ 1 V) (hVdot : ∀ x, lieDeriv V f x ≤ 0)
    (hS : HasCompactSublevelsOn V univ) : s.IsForwardComplete (fun _ => ()) :=
  fun t₀ t₁ x ht hx _ => isForwardCompleteOn_sublevel hF isOpen_univ hf.locallyLipschitzOn
    hV.contDiffOn (fun x _ => hVdot x) (hS (V (x t₀))) t₀ t₁ x ht hx ⟨mem_univ _, le_rfl⟩

/-- The local trap. Under the hypotheses of Lyapunov's theorem the origin has a compact
neighbourhood `Ω ⊆ D` that no trajectory leaves: `Ω = {‖x‖ < r, V x ≤ β}`, with `β` below the
minimum of `V` on the sphere `‖x‖ = r`. -/
private theorem exists_isCompact_isForwardInvariant_nhds (hF : ∀ t x, s.F t x () = f x)
    (hD : IsOpen D) (h0 : (0 : Fin n → ℝ) ∈ D) (hV : ContDiffOn ℝ 1 V D)
    (hVpd : IsPositiveDefiniteOn V 0 D) (hVdot : ∀ x ∈ D, lieDeriv V f x ≤ 0) :
    ∃ Ω ∈ 𝓝 (0 : Fin n → ℝ), IsCompact Ω ∧ Ω ⊆ D ∧ s.IsForwardInvariant (fun _ => ()) Ω := by
  obtain ⟨hVc, hV0, hVpos⟩ := hVpd
  obtain ⟨r, hr, hrD⟩ := nhds_basis_closedBall.mem_iff.1 (hD.mem_nhds h0)
  obtain ⟨m, hm, hmS⟩ : ∃ m > (0 : ℝ), ∀ x ∈ sphere (0 : Fin n → ℝ) r, m ≤ V x :=
    (isCompact_sphere 0 r).exists_forall_le' (hVc.mono (sphere_subset_closedBall.trans hrD))
      fun x hx => hVpos x (hrD (sphere_subset_closedBall hx)) (ne_of_mem_sphere hx hr.ne')
  have hΩ : {x ∈ ball (0 : Fin n → ℝ) r | V x ≤ m / 2} =
      closedBall 0 r ∩ V ⁻¹' Iic (m / 2) := by
    refine Subset.antisymm (fun x hx => ⟨ball_subset_closedBall hx.1, hx.2⟩) fun x hx => ⟨?_, hx.2⟩
    refine mem_ball.2 (lt_of_le_of_ne hx.1 fun h => ?_)
    linarith [hmS x h, mem_Iic.1 hx.2]
  have hΩc : IsClosed {x ∈ ball (0 : Fin n → ℝ) r | V x ≤ m / 2} :=
    hΩ ▸ (hVc.mono hrD).preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Iic
  have hball : ball (0 : Fin n → ℝ) r ⊆ D := ball_subset_closedBall.trans hrD
  refine ⟨{x ∈ ball (0 : Fin n → ℝ) r | V x ≤ m / 2}, ?_,
    (isCompact_closedBall 0 r).of_isClosed_subset hΩc fun x hx => ball_subset_closedBall hx.1,
    fun x hx => hball hx.1, ?_⟩
  · filter_upwards [ball_mem_nhds 0 hr, (hVc.continuousAt (hD.mem_nhds h0)).eventually_lt_const
      (show V 0 < m / 2 by rw [hV0]; positivity)] with x hx hxV using ⟨hx, hxV.le⟩
  · exact (isForwardInvariantWithin_sublevel hF isOpen_ball (hV.mono hball)
      (fun x hx => hVdot x (hball hx)) (m / 2)).isForwardInvariant isOpen_ball hΩc fun x hx => hx.1

/-! ## Lyapunov's theorems -/

/-- **Lyapunov's stability theorem.** Let `D ⊆ ℝⁿ` be open with `0 ∈ D`, `f` locally Lipschitz on
`D`, and `V` continuously differentiable on `D` with `V(0) = 0`, `V(x) > 0` on `D \ {0}` and
`V̇(x) ≤ 0` on `D`. Then the origin is stable.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 9.1. -/
@[blueprint "thm:stable-of-lieDeriv-nonpos"
  (title := "Lyapunov's stability theorem")
  (statement := /-- Let $D \subseteq \mathbb{R}^n$ be open with $0 \in D$, let
    $f : \mathbb{R}^n \to \mathbb{R}^n$ be locally Lipschitz on $D$, and let
    $V : \mathbb{R}^n \to \mathbb{R}$ be continuously differentiable on $D$ with $V(0) = 0$,
    $V(x) > 0$ for all $x \in D \setminus \{0\}$, and $\dot V(x) \le 0$ for all $x \in D$
    (\cref{def:lieDeriv}). Then the origin is a stable equilibrium of $\dot x = f(x)$
    (\cref{def:continuousSystem-stable}). In particular solutions from initial states near the
    origin exist for all $t \ge 0$
    (\cref{thm:continuousSystem-stable-exists-isForwardCompleteOn-ball}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~9.1.
  -/)
  (proof := /-- Given $\varepsilon > 0$, choose $r \le \varepsilon$ with the closed ball
    $\bar B_r \subseteq D$ and let $\alpha = \min_{\lVert x\rVert = r} V(x) > 0$. Choose
    $\delta$ so that $V < \alpha$ on $B_\delta$. Along a solution from $B_\delta$, $V$ does not
    increase, so the solution cannot reach the sphere $\lVert x\rVert = r$: it stays in $\bar B_r$
    and satisfies $\lVert x(t)\rVert < \varepsilon$. -/)]
theorem stable_of_lieDeriv_nonpos (hF : ∀ t x, s.F t x () = f x) (hD : IsOpen D)
    (h0 : (0 : Fin n → ℝ) ∈ D) (hf : LocallyLipschitzOn D f) (hV : ContDiffOn ℝ 1 V D)
    (hV0 : V 0 = 0) (hVpos : ∀ x ∈ D, x ≠ 0 → 0 < V x) (hVdot : ∀ x ∈ D, lieDeriv V f x ≤ 0) :
    s.Stable 0 := by
  have hS : s.StableOn D 0 := s.stableOn_of_lyapunov hF hD hf subset_rfl inter_subset_right
    (fun _ _ _ _ _ hxD => hxD) h0 hV ⟨D, self_mem_nhdsWithin, hV.continuousOn, hV0, hVpos⟩
    (eventually_of_mem self_mem_nhdsWithin hVdot)
  obtain ⟨ρ, hρ, hρD⟩ := Metric.isOpen_iff.1 hD 0 h0
  intro ε hε t₀ ht₀
  obtain ⟨δ, hδ, h⟩ := hS ε hε t₀ ht₀
  exact ⟨min δ ρ, lt_min hδ hρ, fun t₁ x hx _ hx₀ => h t₁ x hx
    (hρD (mem_ball_iff_norm.2 (hx₀.trans_le (min_le_right _ _)))) (hx₀.trans_le (min_le_left _ _))⟩

/-- If the origin of `ẋ = f(x)` is exponentially stable, with `f` locally Lipschitz on an open set
`D` containing it, it is asymptotically stable. No forward completeness is assumed: it holds near
the origin by `ContinuousSystem.Stable.exists_isForwardCompleteOn_ball`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 9.2. -/
@[blueprint "thm:locallyAsymptoticallyStable-of-locallyExponentiallyStable"
  (title := "Exponential stability implies asymptotic stability")
  (latexEnv := "lemma")
  (statement := /-- Let $D \subseteq \mathbb{R}^n$ be open with $0 \in D$, and let
    $f : \mathbb{R}^n \to \mathbb{R}^n$ be locally Lipschitz on $D$. If the origin of
    $\dot x = f(x)$ is exponentially stable
    (\cref{def:continuousSystem-locallyExponentiallyStable}), it is asymptotically stable
    (\cref{def:continuousSystem-locallyAsymptoticallyStable}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~9.2.
  -/)
  (proof := /-- With $k$, $\gamma$, $c$ from exponential stability, $\delta =
    \min(c, \varepsilon / k)$ gives $\lVert x(t)\rVert \le k\lVert x_0\rVert < \varepsilon$, so the
    origin is stable, and therefore solutions from near the origin exist for all $t \ge 0$
    (\cref{thm:continuousSystem-stable-exists-isForwardCompleteOn-ball}); and
    $k e^{-\gamma t}\lVert x_0\rVert \to 0$ gives convergence from the $c$-ball. -/)]
theorem locallyAsymptoticallyStable_of_locallyExponentiallyStable (hF : ∀ t x, s.F t x () = f x)
    (hD : IsOpen D) (h0 : (0 : Fin n → ℝ) ∈ D) (hf : LocallyLipschitzOn D f)
    (h : s.LocallyExponentiallyStable 0) : s.LocallyAsymptoticallyStable 0 := by
  obtain ⟨r, hr, hfc⟩ := h.uniformlyStable.stable.exists_isForwardCompleteOn_ball hF hD hf h0
  exact h.locallyAsymptoticallyStable fun t₀ _ => ⟨r, hr, hfc t₀⟩

/-- **Exponential bound.** If `c₁‖x‖₂² ≤ V(x) ≤ c₂‖x‖₂²` and `V̇(x) ≤ -c₃‖x‖₂²` on `D`, every
trajectory of `ẋ = f(x)` on `[t₀, t₁]` in `D` satisfies
`‖x(t)‖₂ ≤ √(c₂/c₁) e^{-(c₃/(2c₂))(t - t₀)} ‖x(t₀)‖₂`. -/
@[blueprint "thm:lpNorm-two-le-of-lyapunov-decay"
  (title := "Exponential bound from a quadratic Lyapunov function")
  (statement := /-- Let $D \subseteq \mathbb{R}^n$ be open, $V : \mathbb{R}^n \to \mathbb{R}$
    continuously differentiable on $D$, $c_1, c_2 > 0$ and $c_3 \ge 0$ with
    \[
    c_1\lVert x\rVert_2^2 \le V(x) \le c_2\lVert x\rVert_2^2,
    \qquad
    \dot V(x) \le -c_3\lVert x\rVert_2^2
    \qquad \text{for all } x \in D
    \]
    (\cref{def:lieDeriv}). Then every trajectory $x$ of $\dot x = f(x)$
    (\cref{def:continuousSystem-isTrajectoryOn}) on $[t_0, t_1]$ with values in $D$ satisfies
    \[
    \lVert x(t)\rVert_2 \le \sqrt{\frac{c_2}{c_1}}\,
      e^{-\frac{c_3}{2c_2}(t - t_0)}\lVert x(t_0)\rVert_2
    \qquad \text{for all } t \in [t_0, t_1] .
    \] -/)
  (proof := /-- Along $x$, $\dot V \le -(c_3/c_2)V$, so
    $V(x(t)) \le e^{-(c_3/c_2)(t - t_0)}V(x(t_0))$
    (\cref{lem:continuousSystem-isTrajectoryOn-le-mul-exp-of-lieDerivative-le}). Insert the
    quadratic bounds and take square roots. -/)]
theorem lpNorm_two_le_of_lyapunov_decay (hF : ∀ t x, s.F t x () = f x) (hD : IsOpen D)
    (hV : ContDiffOn ℝ 1 V D) {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 ≤ c₃)
    (hbounds : ∀ x ∈ D, c₁ * lpNorm ℝ 2 x ^ 2 ≤ V x ∧ V x ≤ c₂ * lpNorm ℝ 2 x ^ 2)
    (hdecay : ∀ x ∈ D, lieDeriv V f x ≤ -c₃ * lpNorm ℝ 2 x ^ 2) {t₀ t₁ : ℝ}
    {x : ℝ → Fin n → ℝ} (hx : s.IsTrajectoryOn (fun _ => ()) x (Icc t₀ t₁))
    (hxD : ∀ t ∈ Icc t₀ t₁, x t ∈ D) :
    ∀ t ∈ Icc t₀ t₁, lpNorm ℝ 2 (x t) ≤
      √(c₂ / c₁) * Real.exp (-(c₃ / (2 * c₂)) * (t - t₀)) * lpNorm ℝ 2 (x t₀) := by
  intro t ht
  have hVd : ∀ τ ∈ Ioo t₀ t₁, DifferentiableAt ℝ V (x τ) := fun τ hτ =>
    (hV.differentiableOn one_ne_zero).differentiableAt
      (hD.mem_nhds (hxD τ (Ioo_subset_Icc_self hτ)))
  have hVt : V (x t) ≤ V (x t₀) * Real.exp (-(c₃ / c₂) * (t - t₀)) := by
    refine hx.le_mul_exp_of_lieDerivative_le (V := fun _ => V) (S := Prod.snd ⁻¹' D)
      (locallyLipschitzOn_of_contDiffOn_isOpen hD hV).comp_snd hxD
      (.of_forall fun τ hτ => (hVd τ hτ).comp (τ, x τ) differentiableAt_snd)
      (.of_forall fun τ hτ => ?_) t ht
    have hτD := hxD τ (Ioo_subset_Icc_self hτ)
    rw [ContinuousSystem.lieDerivative_eq_fderiv _ _ (hVd τ hτ), hF]
    calc lieDeriv V f (x τ) ≤ -c₃ * lpNorm ℝ 2 (x τ) ^ 2 := hdecay _ hτD
      _ = -(c₃ / c₂) * (c₂ * lpNorm ℝ 2 (x τ) ^ 2) := by field_simp
      _ ≤ -(c₃ / c₂) * V (x τ) :=
          mul_le_mul_of_nonpos_left (hbounds _ hτD).2 (neg_nonpos.2 (by positivity))
  have hexp : Real.exp (-(c₃ / c₂) * (t - t₀)) =
      Real.exp (-(c₃ / (2 * c₂)) * (t - t₀)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  refine (sq_le_sq₀ (apply_nonneg _ _) (by positivity)).1 ?_
  calc lpNorm ℝ 2 (x t) ^ 2 ≤ V (x t) / c₁ :=
        (le_div_iff₀' hc₁).2 (hbounds _ (hxD t ht)).1
    _ ≤ c₂ * lpNorm ℝ 2 (x t₀) ^ 2 * Real.exp (-(c₃ / c₂) * (t - t₀)) / c₁ := by
        gcongr
        exact hVt.trans (by gcongr; exact (hbounds _ (hxD t₀ ⟨le_rfl, ht.1.trans ht.2⟩)).2)
    _ = (√(c₂ / c₁) * Real.exp (-(c₃ / (2 * c₂)) * (t - t₀)) * lpNorm ℝ 2 (x t₀)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), hexp]
        ring

/-- An exponential bound in the Euclidean norm is one in the norm of `ℝⁿ`, with a larger
constant. -/
private theorem exists_norm_le_mul_exp_of_lpNorm_two_le {c : ℝ} (hc : 0 < c) :
    ∃ k > (0 : ℝ), ∀ (y z : Fin n → ℝ) (e : ℝ), 0 ≤ e → lpNorm ℝ 2 y ≤ c * e * lpNorm ℝ 2 z →
      ‖y‖ ≤ k * ‖z‖ * e := by
  set K := ‖(WithVectorNorm.continuousLinearEquiv (lpNorm ℝ 2 : VectorNorm ℝ (Fin n → ℝ)) :
    (Fin n → ℝ) →L[ℝ] WithVectorNorm (lpNorm ℝ 2 : VectorNorm ℝ (Fin n → ℝ)))‖
  have hK : ∀ z : Fin n → ℝ, lpNorm ℝ 2 z ≤ (K + 1) * ‖z‖ := fun z =>
    ((lpNorm ℝ 2).le_mul_norm z).trans (by gcongr; linarith)
  refine ⟨c * (K + 1), by positivity, fun y z e he h => ?_⟩
  calc ‖y‖ ≤ lpNorm ℝ 2 y := norm_le_lpNorm 2 y
    _ ≤ c * e * lpNorm ℝ 2 z := h
    _ ≤ c * e * ((K + 1) * ‖z‖) := by gcongr; exact hK z
    _ = c * (K + 1) * ‖z‖ * e := by ring

/-- Quadratic bounds make `V` positive definite. -/
private theorem isPositiveDefiniteOn_of_quadratic_bounds (hV : ContDiffOn ℝ 1 V D)
    (h0 : (0 : Fin n → ℝ) ∈ D) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hbounds : ∀ x ∈ D, c₁ * lpNorm ℝ 2 x ^ 2 ≤ V x ∧ V x ≤ c₂ * lpNorm ℝ 2 x ^ 2) :
    IsPositiveDefiniteOn V 0 D := by
  refine ⟨hV.continuousOn, le_antisymm (by simpa using (hbounds 0 h0).2)
    (by simpa using (hbounds 0 h0).1), fun x hx hx0 => lt_of_lt_of_le ?_ (hbounds x hx).1⟩
  have := (norm_pos_iff.2 hx0).trans_le (norm_le_lpNorm 2 x)
  positivity

/-- Lyapunov's exponential stability theorem: if `c₁‖x‖₂² ≤ V(x) ≤ c₂‖x‖₂²` and
`V̇(x) ≤ -c₃‖x‖₂²` on an open set `D ∋ 0`, the origin of `ẋ = f(x)` is exponentially stable.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 9.3. -/
@[blueprint "thm:locallyExponentiallyStable-of-quadratic-bounds"
  (title := "Exponential stability from a quadratic Lyapunov function")
  (statement := /-- Let $D \subseteq \mathbb{R}^n$ be open with $0 \in D$, let
    $f : \mathbb{R}^n \to \mathbb{R}^n$, and let $V : \mathbb{R}^n \to \mathbb{R}$ be continuously
    differentiable on $D$. Suppose $c_1, c_2, c_3 > 0$ and, for all $x \in D$
    (\cref{def:lieDeriv}),
    \[
    c_1\lVert x\rVert_2^2 \le V(x) \le c_2\lVert x\rVert_2^2,
    \qquad
    \dot V(x) \le -c_3\lVert x\rVert_2^2 .
    \]
    Then the origin is exponentially stable for $\dot x = f(x)$
    (\cref{def:continuousSystem-locallyExponentiallyStable}). If $f$ is locally Lipschitz on $D$,
    solutions from initial states near the origin exist for all $t \ge 0$
    (\cref{thm:continuousSystem-stable-exists-isForwardCompleteOn-ball}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~9.3.
  -/)
  (proof := /-- $V$ is positive definite, so a small sublevel set of $V$ is a neighbourhood of the
    origin in $D$ that no solution leaves. Along solutions in it $\dot V \le -(c_3/c_2) V$, so
    $V(x(t)) \le e^{-(c_3/c_2)(t - t_0)} V(x(t_0))$, and the quadratic bounds turn this into
    $\lVert x(t)\rVert_2 \le \sqrt{c_2/c_1}\, e^{-(c_3/(2c_2))(t - t_0)}\lVert x(t_0)\rVert_2$
    (\cref{thm:lpNorm-two-le-of-lyapunov-decay}). -/)]
theorem locallyExponentiallyStable_of_quadratic_bounds (hF : ∀ t x, s.F t x () = f x)
    (hD : IsOpen D) (h0 : (0 : Fin n → ℝ) ∈ D) (hV : ContDiffOn ℝ 1 V D) {c₁ c₂ c₃ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hbounds : ∀ x ∈ D, c₁ * lpNorm ℝ 2 x ^ 2 ≤ V x ∧ V x ≤ c₂ * lpNorm ℝ 2 x ^ 2)
    (hdecay : ∀ x ∈ D, lieDeriv V f x ≤ -c₃ * lpNorm ℝ 2 x ^ 2) :
    s.LocallyExponentiallyStable 0 := by
  obtain ⟨Ω, hΩ, -, hΩD, hΩinv⟩ := exists_isCompact_isForwardInvariant_nhds hF hD h0 hV
    (isPositiveDefiniteOn_of_quadratic_bounds hV h0 hc₁ hbounds)
    fun x hx => (hdecay x hx).trans (by nlinarith [sq_nonneg (lpNorm ℝ 2 x)])
  obtain ⟨c, hc, hcΩ⟩ := Metric.mem_nhds_iff.1 hΩ
  obtain ⟨k, hk, hnorm⟩ := exists_norm_le_mul_exp_of_lpNorm_two_le (n := n)
    (Real.sqrt_pos.2 (div_pos hc₂ hc₁))
  refine ⟨c, hc, k, hk, c₃ / (2 * c₂), by positivity, fun t₀ _ t₁ x hx _ hx₀ t ht => ?_⟩
  have hxΩ := hΩinv t₀ t₁ x hx (hcΩ (mem_ball_iff_norm.2 hx₀))
  simpa only [sub_zero] using hnorm _ _ _ (Real.exp_pos _).le
    (lpNorm_two_le_of_lyapunov_decay hF hD hV hc₁ hc₂ hc₃.le hbounds hdecay hx
      (fun τ hτ => hΩD (hxΩ τ hτ)) t ht)

/-- Under the hypotheses of Lyapunov's exponential stability theorem, every solution starting in
some neighbourhood of the origin obeys the explicit bound
`‖x(t)‖₂ ≤ √(c₂/c₁) e^{-(c₃/(2c₂))t} ‖x(0)‖₂` for all `t ≥ 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 9.3. -/
@[blueprint "thm:exists-nhds-lpNorm-two-le-of-quadratic-bounds"
  (title := "The explicit exponential bound")
  (statement := /-- Under the hypotheses of
    \cref{thm:locallyExponentiallyStable-of-quadratic-bounds}, there is a neighbourhood $U$ of the
    origin such that every solution $x$ on $[0, \infty)$
    (\cref{def:continuousSystem-isTrajectoryOn}) with $x(0) \in U$ satisfies
    \[
    \lVert x(t)\rVert_2 \le \sqrt{\frac{c_2}{c_1}}\, e^{-\frac{c_3}{2c_2} t}\lVert x(0)\rVert_2
    \qquad \text{for all } t \ge 0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~9.3.
  -/)
  (proof := /-- As in \cref{thm:locallyExponentiallyStable-of-quadratic-bounds}: take for $U$ a
    neighbourhood that solutions do not leave, and compare $V(x(t))$ with
    $e^{-(c_3/c_2)t}V(x(0))$. -/)]
theorem exists_nhds_lpNorm_two_le_of_quadratic_bounds (hF : ∀ t x, s.F t x () = f x)
    (hD : IsOpen D) (h0 : (0 : Fin n → ℝ) ∈ D) (hV : ContDiffOn ℝ 1 V D) {c₁ c₂ c₃ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hbounds : ∀ x ∈ D, c₁ * lpNorm ℝ 2 x ^ 2 ≤ V x ∧ V x ≤ c₂ * lpNorm ℝ 2 x ^ 2)
    (hdecay : ∀ x ∈ D, lieDeriv V f x ≤ -c₃ * lpNorm ℝ 2 x ^ 2) :
    ∃ U ∈ 𝓝 (0 : Fin n → ℝ), ∀ x, s.IsTrajectoryOn (fun _ => ()) x (Ici 0) → x 0 ∈ U →
      ∀ t, 0 ≤ t → lpNorm ℝ 2 (x t) ≤
        √(c₂ / c₁) * Real.exp (-(c₃ / (2 * c₂)) * t) * lpNorm ℝ 2 (x 0) := by
  obtain ⟨Ω, hΩ, -, hΩD, hΩinv⟩ := exists_isCompact_isForwardInvariant_nhds hF hD h0 hV
    (isPositiveDefiniteOn_of_quadratic_bounds hV h0 hc₁ hbounds)
    fun x hx => (hdecay x hx).trans (by nlinarith [sq_nonneg (lpNorm ℝ 2 x)])
  refine ⟨Ω, hΩ, fun x hx hx₀ t ht => ?_⟩
  simpa only [sub_zero] using lpNorm_two_le_of_lyapunov_decay hF hD hV hc₁ hc₂ hc₃.le hbounds
    hdecay (hx.mono Icc_subset_Ici_self)
    (fun τ hτ => hΩD (hx.mapsTo_of_isForwardInvariant hΩinv hx₀ hτ.1)) t ⟨ht, le_rfl⟩

/-- If the quadratic bounds of Lyapunov's exponential stability theorem hold on `ℝⁿ`, every
solution obeys `‖x(t)‖₂ ≤ √(c₂/c₁) e^{-(c₃/(2c₂))t} ‖x(0)‖₂` for all `t ≥ 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 9.3. -/
@[blueprint "thm:lpNorm-two-le-of-quadratic-bounds-univ"
  (title := "The explicit exponential bound, global case")
  (statement := /-- Under the hypotheses of
    \cref{thm:locallyExponentiallyStable-of-quadratic-bounds} with $D = \mathbb{R}^n$, every
    solution $x$ on $[0, \infty)$ (\cref{def:continuousSystem-isTrajectoryOn}) satisfies
    \[
    \lVert x(t)\rVert_2 \le \sqrt{\frac{c_2}{c_1}}\, e^{-\frac{c_3}{2c_2} t}\lVert x(0)\rVert_2
    \qquad \text{for all } t \ge 0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~9.3.
  -/)
  (proof := /-- With $D = \mathbb{R}^n$ no solution can leave $D$, and
    \cref{thm:lpNorm-two-le-of-lyapunov-decay} applies from every $x(0)$. -/)]
theorem lpNorm_two_le_of_quadratic_bounds_univ (hF : ∀ t x, s.F t x () = f x)
    (hV : ContDiff ℝ 1 V) {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hbounds : ∀ x, c₁ * lpNorm ℝ 2 x ^ 2 ≤ V x ∧ V x ≤ c₂ * lpNorm ℝ 2 x ^ 2)
    (hdecay : ∀ x, lieDeriv V f x ≤ -c₃ * lpNorm ℝ 2 x ^ 2) {x : ℝ → Fin n → ℝ}
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0)) :
    ∀ t, 0 ≤ t → lpNorm ℝ 2 (x t) ≤
      √(c₂ / c₁) * Real.exp (-(c₃ / (2 * c₂)) * t) * lpNorm ℝ 2 (x 0) := by
  intro t ht
  simpa only [sub_zero] using lpNorm_two_le_of_lyapunov_decay hF isOpen_univ hV.contDiffOn hc₁ hc₂
    hc₃.le (fun x _ => hbounds x) (fun x _ => hdecay x) (hx.mono Icc_subset_Ici_self)
    (fun _ _ => mem_univ _) t ⟨ht, le_rfl⟩

/-- If the quadratic bounds of Lyapunov's exponential stability theorem hold on `ℝⁿ`, the origin
is globally exponentially stable. Solutions from every initial state exist for all `t ≥ 0` by
`isForwardComplete_of_quadratic_bounds`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 9.3. -/
@[blueprint "thm:globallyExponentiallyStable-of-quadratic-bounds"
  (title := "Global exponential stability from a quadratic Lyapunov function")
  (statement := /-- Under the hypotheses of
    \cref{thm:locallyExponentiallyStable-of-quadratic-bounds} with $D = \mathbb{R}^n$, the origin
    is globally exponentially stable (\cref{def:continuousSystem-globallyExponentiallyStable}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~9.3.
  -/)
  (proof := /-- The bound of \cref{thm:lpNorm-two-le-of-lyapunov-decay} on all of $\mathbb{R}^n$
    gives the rate $c_3/(2c_2)$. -/)]
theorem globallyExponentiallyStable_of_quadratic_bounds (hF : ∀ t x, s.F t x () = f x)
    (hV : ContDiff ℝ 1 V) {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hbounds : ∀ x, c₁ * lpNorm ℝ 2 x ^ 2 ≤ V x ∧ V x ≤ c₂ * lpNorm ℝ 2 x ^ 2)
    (hdecay : ∀ x, lieDeriv V f x ≤ -c₃ * lpNorm ℝ 2 x ^ 2) :
    s.GloballyExponentiallyStable 0 := by
  obtain ⟨k, hk, hnorm⟩ := exists_norm_le_mul_exp_of_lpNorm_two_le (n := n)
    (Real.sqrt_pos.2 (div_pos hc₂ hc₁))
  refine ⟨k, hk, c₃ / (2 * c₂), by positivity, fun t₀ _ t₁ x hx _ t ht => ?_⟩
  simpa only [sub_zero] using hnorm _ _ _ (Real.exp_pos _).le
    (lpNorm_two_le_of_lyapunov_decay hF isOpen_univ hV.contDiffOn hc₁ hc₂ hc₃.le
      (fun x _ => hbounds x) (fun x _ => hdecay x) hx (fun _ _ => mem_univ _) t ht)

/-- If the quadratic bounds of Lyapunov's exponential stability theorem hold on `ℝⁿ` and `f` is
locally Lipschitz, solutions of `ẋ = f(x)` from every initial state exist for all `t ≥ 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 9.3. -/
@[blueprint "thm:isForwardComplete-of-quadratic-bounds"
  (title := "Forward completeness from a quadratic Lyapunov function")
  (statement := /-- Let $f : \mathbb{R}^n \to \mathbb{R}^n$ be locally Lipschitz and
    $V : \mathbb{R}^n \to \mathbb{R}$ continuously differentiable, and suppose $c_1 > 0$ with
    $c_1\lVert x\rVert_2^2 \le V(x)$ and $\dot V(x) \le 0$ for all $x$ (\cref{def:lieDeriv}). Then
    $\dot x = f(x)$ is forward complete (\cref{def:continuousSystem-isForwardComplete}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~9.3.
  -/)
  (proof := /-- Sublevel sets of $V$ are compact by the quadratic bound; apply
    \cref{thm:isForwardComplete-of-hasCompactSublevelsOn}. -/)]
theorem isForwardComplete_of_quadratic_bounds (hF : ∀ t x, s.F t x () = f x)
    (hf : LocallyLipschitz f) (hV : ContDiff ℝ 1 V) {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hbound : ∀ x, c₁ * lpNorm ℝ 2 x ^ 2 ≤ V x) (hVdot : ∀ x, lieDeriv V f x ≤ 0) :
    s.IsForwardComplete (fun _ => ()) := by
  refine isForwardComplete_of_hasCompactSublevelsOn hF hf hV hVdot fun b => ?_
  refine ((lpNorm ℝ 2).isCompact_le √(b / c₁)).of_isClosed_subset
    (isClosed_univ.inter (isClosed_le hV.continuous continuous_const)) fun x hx => ?_
  exact Real.le_sqrt_of_sq_le ((le_div_iff₀' hc₁).2 ((hbound x).trans hx.2))

/-! ## LaSalle's invariance principle -/

/-- LaSalle's invariance principle, part (ii): let `V̇ ≤ 0` on `D` and suppose no trajectory other
than `x ≡ 0` stays in `{V̇ = 0}` for all `t ≥ 0`. Then every trajectory starting in a compact
forward invariant set `Ω ⊆ D` converges to the origin.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 9.4. -/
@[blueprint "thm:tendsto-zero-of-lasalle"
  (title := "LaSalle's invariance principle: convergence")
  (statement := /-- Let $D \subseteq \mathbb{R}^n$ be open, let
    $f : \mathbb{R}^n \to \mathbb{R}^n$ be locally Lipschitz on $D$, and let
    $V : \mathbb{R}^n \to \mathbb{R}$ be continuously differentiable on $D$ with $\dot V(x) \le 0$
    for all $x \in D$ (\cref{def:lieDeriv}). Suppose every solution $x$ on $[0, \infty)$
    (\cref{def:continuousSystem-isTrajectoryOn}) with values in $D$ and $\dot V(x(t)) = 0$ for all
    $t \ge 0$ is $x(t) = 0$ for all $t \ge 0$. Let $\Omega \subseteq D$ be compact and forward
    invariant within $D$ (\cref{def:continuousSystem-isForwardInvariantWithin}). Then every
    solution $x$ on $[t_0, \infty)$ with $x(t_0) \in \Omega$ converges to the origin.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~9.4.
  -/)
  (proof := /-- The solution stays in $\Omega$ and approaches the largest invariant subset of
    $\{x \in \Omega : \dot V(x) = 0\}$ (\cref{ctds:thm:invariance-principle}). A solution from a
    point $p$ of this invariant set exists for all $t \ge 0$, because $\Omega$ is compact, and
    stays in $\{\dot V = 0\}$; by hypothesis it is $0$, so $p = 0$. -/)]
theorem tendsto_zero_of_lasalle (hF : ∀ t x, s.F t x () = f x) (hD : IsOpen D)
    (hf : LocallyLipschitzOn D f) (hV : ContDiffOn ℝ 1 V D) (hVdot : ∀ x ∈ D, lieDeriv V f x ≤ 0)
    (hZ : ∀ x, s.IsTrajectoryOn (fun _ => ()) x (Ici 0) → MapsTo x (Ici 0) D →
      (∀ t, 0 ≤ t → lieDeriv V f (x t) = 0) → ∀ t, 0 ≤ t → x t = 0)
    {Ω : Set (Fin n → ℝ)} (hΩ : IsCompact Ω) (hΩD : Ω ⊆ D)
    (hΩinv : s.IsForwardInvariantWithin (fun _ => ()) D Ω) {t₀ : ℝ} {x : ℝ → Fin n → ℝ}
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici t₀)) (hx₀ : x t₀ ∈ Ω) :
    Tendsto x atTop (𝓝 0) := by
  have hinv : s.IsForwardInvariant (fun _ => ()) Ω := hΩinv.isForwardInvariant hD hΩ.isClosed hΩD
  -- the only invariant subset of `{V̇ = 0}` in `Ω` is `{0}`
  have hN : ∀ N ⊆ {y ∈ Ω | fderiv ℝ V y (f y) = 0}, s.IsForwardInvariant (fun _ => ()) N →
      N ⊆ {0} := by
    intro N hNΩ hNinv p hp
    obtain ⟨y, hy, rfl⟩ := (s.isForwardCompleteOn_of_mapsTo_isCompact hF hD hf hΩ hΩD subset_rfl
      fun t₁ y hy hy₀ _ => hinv 0 t₁ y hy hy₀).exists_isTrajectoryOn (hNΩ hp).1
    have hyN := hy.mapsTo_of_isForwardInvariant hNinv hp
    exact hZ y hy (fun t ht => hΩD (hNΩ (hyN ht)).1) (fun t ht => (hNΩ (hyN ht)).2) 0 le_rfl
  -- shift the initial time to `0`
  have hy : s.IsTrajectoryOn (fun _ => ()) (fun t => x (t + t₀)) (Ici 0) :=
    hx.comp_add_of_mapsTo (s.F_eq_of_timeInvariant hF) t₀ fun t ht => by
      simpa using ht
  obtain ⟨b, hb⟩ := s.krasovskii_lasalle hF hD hf hΩD
    (s.trajectories_bounded_of_isForwardInvariant hΩ.isBounded hinv) hΩ.isClosed hinv hV
    (fun y hy => hVdot y (hΩD hy)) hy (by simpa using hx₀)
  have hlim : Tendsto (fun t => x (t + t₀)) atTop (𝓝 0) := by
    rw [← nhdsSet_singleton]
    exact hb.mono_right (nhdsSet_mono (sUnion_subset fun N hN' =>
      hN N (hN'.1.trans inter_subset_left) hN'.2))
  simpa [Function.comp_def] using
    hlim.comp (tendsto_atTop_add_const_right atTop (-t₀) tendsto_id)

/-- LaSalle's invariance principle, part (ii): under the hypotheses of `tendsto_zero_of_lasalle`,
every compact forward invariant set `Ω ⊆ D` lies in the region of attraction of the origin.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 9.4. -/
@[blueprint "thm:subset-regionOfAttraction-of-lasalle"
  (title := "LaSalle's invariance principle: region of attraction")
  (statement := /-- Under the hypotheses of \cref{thm:tendsto-zero-of-lasalle}, every compact set
    $\Omega \subseteq D$ that is forward invariant within $D$
    (\cref{def:continuousSystem-isForwardInvariantWithin}) lies in the region of attraction of the
    origin relative to $D$ (\cref{def:continuousSystem-regionOfAttraction}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~9.4.
  -/)
  (proof := /-- From $x_0 \in \Omega$ a solution exists for all $t \ge 0$, because it is confined
    to the compact set $\Omega$
    (\cref{thm:continuousSystem-isForwardCompleteOn-of-mapsTo-isCompact}), and every such solution
    converges to the origin by \cref{thm:tendsto-zero-of-lasalle}. -/)]
theorem subset_regionOfAttraction_of_lasalle (hF : ∀ t x, s.F t x () = f x) (hD : IsOpen D)
    (hf : LocallyLipschitzOn D f) (hV : ContDiffOn ℝ 1 V D) (hVdot : ∀ x ∈ D, lieDeriv V f x ≤ 0)
    (hZ : ∀ x, s.IsTrajectoryOn (fun _ => ()) x (Ici 0) → MapsTo x (Ici 0) D →
      (∀ t, 0 ≤ t → lieDeriv V f (x t) = 0) → ∀ t, 0 ≤ t → x t = 0)
    {Ω : Set (Fin n → ℝ)} (hΩ : IsCompact Ω) (hΩD : Ω ⊆ D)
    (hΩinv : s.IsForwardInvariantWithin (fun _ => ()) D Ω) :
    Ω ⊆ s.regionOfAttraction D 0 := by
  rw [ContinuousSystem.regionOfAttraction_eq]
  refine fun x₀ hx₀ => ⟨hΩD hx₀, fun t₀ _ => ⟨?_, ?_⟩⟩
  · refine s.isForwardCompleteOn_of_mapsTo_isCompact hF hD hf hΩ hΩD
      (singleton_subset_iff.2 hx₀) fun t₁ x hx hxx₀ hxD => ?_
    exact hΩinv t₀ t₁ x hx (mem_singleton_iff.1 hxx₀ ▸ hx₀) hxD
  · rintro x hx rfl
    exact tendsto_zero_of_lasalle hF hD hf hV hVdot hZ hΩ hΩD hΩinv hx hx₀

/-- LaSalle's invariance principle, part (i): if `V` is positive definite on `D` with `V̇ ≤ 0`, and
no trajectory other than `x ≡ 0` stays in `{V̇ = 0}` for all `t ≥ 0`, the origin is asymptotically
stable.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 9.4. -/
@[blueprint "thm:locallyAsymptoticallyStable-of-lasalle"
  (title := "LaSalle's invariance principle: asymptotic stability")
  (statement := /-- Let $D \subseteq \mathbb{R}^n$ be open with $0 \in D$, let
    $f : \mathbb{R}^n \to \mathbb{R}^n$ be locally Lipschitz on $D$, and let
    $V : \mathbb{R}^n \to \mathbb{R}$ be continuously differentiable and positive definite on $D$
    (\cref{def:isPositiveDefiniteOn}) with $\dot V(x) \le 0$ for all $x \in D$
    (\cref{def:lieDeriv}). Suppose every solution $x$ on $[0, \infty)$
    (\cref{def:continuousSystem-isTrajectoryOn}) with values in $D$ and $\dot V(x(t)) = 0$ for all
    $t \ge 0$ is $x(t) = 0$ for all $t \ge 0$. Then the origin is asymptotically stable
    (\cref{def:continuousSystem-locallyAsymptoticallyStable}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~9.4.
  -/)
  (proof := /-- The origin is stable by \cref{thm:stable-of-lieDeriv-nonpos}. A small sublevel set
    of $V$ is a compact forward invariant neighbourhood of the origin, and lies in the region of
    attraction by \cref{thm:subset-regionOfAttraction-of-lasalle}. -/)]
theorem locallyAsymptoticallyStable_of_lasalle (hF : ∀ t x, s.F t x () = f x) (hD : IsOpen D)
    (h0 : (0 : Fin n → ℝ) ∈ D) (hf : LocallyLipschitzOn D f) (hV : ContDiffOn ℝ 1 V D)
    (hVpd : IsPositiveDefiniteOn V 0 D) (hVdot : ∀ x ∈ D, lieDeriv V f x ≤ 0)
    (hZ : ∀ x, s.IsTrajectoryOn (fun _ => ()) x (Ici 0) → MapsTo x (Ici 0) D →
      (∀ t, 0 ≤ t → lieDeriv V f (x t) = 0) → ∀ t, 0 ≤ t → x t = 0) :
    s.LocallyAsymptoticallyStable 0 := by
  obtain ⟨Ω, hΩ, hΩc, hΩD, hΩinv⟩ := exists_isCompact_isForwardInvariant_nhds hF hD h0 hV hVpd hVdot
  obtain ⟨c, hc, hcΩ⟩ := Metric.mem_nhds_iff.1 hΩ
  refine ⟨stable_of_lieDeriv_nonpos hF hD h0 hf hV hVpd.2.1 hVpd.2.2 hVdot,
    fun t₀ _ => ⟨c, hc, ?_, fun x hx _ hx₀ => ?_⟩⟩
  · exact s.isForwardCompleteOn_of_mapsTo_isCompact hF hD hf hΩc hΩD
      (inter_subset_left.trans hcΩ) fun t₁ x hx hx₀ _ => hΩinv t₀ t₁ x hx (hcΩ hx₀.1)
  · exact tendsto_zero_of_lasalle hF hD hf hV hVdot hZ hΩc hΩD hΩinv.isForwardInvariantWithin hx
      (hcΩ (mem_ball_iff_norm.2 hx₀))

/-- LaSalle's invariance principle, part (iii): under the hypotheses of part (i) with `D = ℝⁿ`, if
`V` is radially unbounded, the origin is globally asymptotically stable.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 9.4. -/
@[blueprint "thm:globallyAsymptoticallyStable-of-lasalle"
  (title := "LaSalle's invariance principle: global asymptotic stability")
  (statement := /-- Under the hypotheses of \cref{thm:locallyAsymptoticallyStable-of-lasalle} with
    $D = \mathbb{R}^n$, if $V$ is radially unbounded (\cref{def:isRadiallyUnbounded}), then the
    origin is globally asymptotically stable
    (\cref{def:continuousSystem-globallyAsymptoticallyStable}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~9.4.
  -/)
  (proof := /-- Every sublevel set $\{V \le c\}$ is compact because $V$ is radially unbounded,
    and forward invariant because $\dot V \le 0$
    (\cref{lem:isForwardInvariantWithin-sublevel}). Hence the system is forward complete
    (\cref{thm:isForwardComplete-of-hasCompactSublevelsOn}); every $x_0$ lies in one of these
    sets, so \cref{thm:tendsto-zero-of-lasalle} applies from every $x_0$. -/)]
theorem globallyAsymptoticallyStable_of_lasalle (hF : ∀ t x, s.F t x () = f x)
    (hf : LocallyLipschitz f) (hV : ContDiff ℝ 1 V) (hVpd : IsPositiveDefiniteOn V 0 univ)
    (hVdot : ∀ x, lieDeriv V f x ≤ 0)
    (hZ : ∀ x, s.IsTrajectoryOn (fun _ => ()) x (Ici 0) →
      (∀ t, 0 ≤ t → lieDeriv V f (x t) = 0) → ∀ t, 0 ≤ t → x t = 0)
    (hVru : IsRadiallyUnbounded V) :
    s.GloballyAsymptoticallyStable 0 := by
  have hS : HasCompactSublevelsOn V univ := fun b => by
    obtain ⟨R, hR⟩ := hVru (b + 1)
    refine ((lpNorm ℝ 2).isCompact_le R).of_isClosed_subset
      (isClosed_univ.inter (isClosed_le hV.continuous continuous_const)) fun x hx => ?_
    by_contra h
    linarith [hR x (lt_of_not_ge h).le, hx.2]
  refine ⟨stable_of_lieDeriv_nonpos hF isOpen_univ (mem_univ _) hf.locallyLipschitzOn hV.contDiffOn
    hVpd.2.1 hVpd.2.2 fun x _ => hVdot x, fun t₀ _ =>
      ⟨isForwardComplete_of_hasCompactSublevelsOn hF hf hV hVdot hS t₀, fun x hx _ => ?_⟩⟩
  exact tendsto_zero_of_lasalle hF isOpen_univ hf.locallyLipschitzOn hV.contDiffOn
    (fun x _ => hVdot x) (fun x hx _ => hZ x hx) (hS (V (x t₀))) (subset_univ _)
    (isForwardInvariantWithin_sublevel hF isOpen_univ hV.contDiffOn (fun x _ => hVdot x) _) hx
    ⟨mem_univ _, le_rfl⟩

end Lyapunov

/-! ## The stability hierarchy is strict -/

section Hierarchy

variable {Y : Type*}

/-- The origin of `ẋ = -x³` is globally asymptotically stable.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 9.2. -/
@[blueprint "lem:globallyAsymptoticallyStable-cubic"
  (title := "The cubic system is globally asymptotically stable")
  (latexEnv := "lemma")
  (statement := /-- The origin of $\dot x = -x^3$ on $\mathbb{R}$ is globally asymptotically
    stable (\cref{def:continuousSystem-globallyAsymptoticallyStable}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~9.2.
  -/)
  (proof := /-- $V(x) = x^2$ is positive definite with compact sublevel sets, and
    $\dot V(x) = -2x^4 < 0$ for $x \ne 0$ (\cref{ctds:thm:Lyapunov:gas}). -/)]
lemma globallyAsymptoticallyStable_cubic {s : ContinuousSystem ℝ Unit Y}
    (hF : ∀ t x, s.F t x () = -x ^ 3) : s.GloballyAsymptoticallyStable 0 := by
  refine s.globallyAsymptoticallyStable_of_lyapunov (f := fun x => -x ^ 3) (V := fun x => x ^ 2) hF
    (ContDiff.locallyLipschitz (𝕂 := ℝ) (by fun_prop)) (by fun_prop)
    ⟨by fun_prop, by simp, fun x _ hx => by positivity⟩ (fun x hx => ?_) fun b => ?_
  · have h4 : 0 < x ^ 4 := by positivity
    simp only [fderiv_eq_smul_deriv, deriv_pow_field, smul_eq_mul]
    push_cast
    nlinarith
  · refine (isCompact_Icc (a := -√b) (b := √b)).of_isClosed_subset
      (isClosed_univ.inter (isClosed_le (continuous_pow 2) continuous_const)) fun x hx => ?_
    exact abs_le.1 (Real.abs_le_sqrt hx.2)

/-- `x(t) = x₀/√(1 + 2x₀²t)` solves `ẋ = -x³` for `t ≥ 0`. -/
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

/-- The origin of `ẋ = -x³` is not exponentially stable.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 9.2. -/
@[blueprint "lem:not-locallyExponentiallyStable-cubic"
  (title := "The cubic system is not exponentially stable")
  (latexEnv := "lemma")
  (statement := /-- The origin of $\dot x = -x^3$ on $\mathbb{R}$ is not exponentially stable
    (\cref{def:continuousSystem-locallyExponentiallyStable}). With
    \cref{lem:globallyAsymptoticallyStable-cubic}, asymptotic stability does not imply exponential
    stability.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~9.2.
  -/)
  (proof := /-- The solution $x_0/\sqrt{1 + 2x_0^2 t}$ decays like $t^{-1/2}$, which no bound
    $k e^{-\gamma t}\lvert x_0\rvert$ with $\gamma > 0$ dominates for large $t$. -/)]
lemma not_locallyExponentiallyStable_cubic {s : ContinuousSystem ℝ Unit Y}
    (hF : ∀ t x, s.F t x () = -x ^ 3) : ¬ s.LocallyExponentiallyStable 0 := by
  rintro ⟨c, hc, k, hk, γ, hγ, h⟩
  set a : ℝ := min (c / 2) (√γ / 2)
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  have hac : a < c := (min_le_left _ _).trans_lt (by linarith)
  have ha2 : a ^ 2 < γ := by
    have h1 : a ≤ √γ / 2 := min_le_right _ _
    nlinarith [Real.sqrt_nonneg γ, Real.sq_sqrt hγ.le]
  set x : ℝ → ℝ := fun t => a / √(1 + 2 * a ^ 2 * t)
  have hx : ∀ t, s.IsTrajectoryOn (fun _ => ()) x (Icc 0 t) := fun t =>
    (s.isTrajectoryOn_iff_isIntegralCurveOn_of_continuous
      (s.continuous_uncurry_vectorField_of_timeInvariant (f := fun x => -x ^ 3) hF (by fun_prop))
      ordConnected_Icc).2 fun τ hτ => by
        simpa only [ContinuousSystem.vectorField_apply, hF] using
          (hasDerivAt_cubic_sol a τ hτ.1).hasDerivWithinAt
  have hx0 : x 0 = a := by simp [x]
  -- `e^{-(γ - a²)t} → 0`, so eventually it is below `1/k`.
  have hlim : Tendsto (fun t : ℝ => Real.exp (-(γ - a ^ 2) * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
  obtain ⟨t, ht, ht0⟩ := ((hlim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / k))).and
    (eventually_ge_atTop 0)).exists
  have hs : 0 < √(1 + 2 * a ^ 2 * t) := Real.sqrt_pos.2 (by positivity)
  have hb : a / √(1 + 2 * a ^ 2 * t) ≤ k * a * Real.exp (-γ * t) := by
    have := h 0 le_rfl t x (hx t) (mem_univ _) (by simpa [hx0, abs_of_pos ha] using hac) t
      ⟨ht0, le_rfl⟩
    simpa only [sub_zero, hx0, Real.norm_of_nonneg ha.le,
      show ‖x t‖ = x t from Real.norm_of_nonneg (div_pos ha hs).le] using this
  -- `√(1 + 2a²t) ≤ e^{a²t}`
  have hsq : √(1 + 2 * a ^ 2 * t) ≤ Real.exp (a ^ 2 * t) := by
    rw [Real.sqrt_le_left (Real.exp_pos _).le, ← Real.exp_nat_mul]
    have := Real.add_one_le_exp (2 * a ^ 2 * t)
    push_cast
    rw [← mul_assoc]; linarith
  have h1 : 1 ≤ k * Real.exp (-(γ - a ^ 2) * t) := by
    refine le_of_mul_le_mul_left ?_ ha
    calc a * 1 ≤ k * a * Real.exp (-γ * t) * √(1 + 2 * a ^ 2 * t) := by
          rw [mul_one]; exact (div_le_iff₀ hs).1 hb
      _ ≤ k * a * Real.exp (-γ * t) * Real.exp (a ^ 2 * t) := by gcongr
      _ = a * (k * Real.exp (-(γ - a ^ 2) * t)) := by
          rw [show -(γ - a ^ 2) * t = -γ * t + a ^ 2 * t by ring, Real.exp_add]; ring
  have h2 : k * Real.exp (-(γ - a ^ 2) * t) < 1 := (lt_div_iff₀' hk).1 ht
  linarith

/-- The origin of the harmonic oscillator is stable. Its solutions exist for all `t ≥ 0` by
`ContinuousLTV.isForwardCompleteOn`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 9.2. -/
@[blueprint "lem:stable-rotation"
  (title := "The harmonic oscillator is stable")
  (latexEnv := "lemma")
  (statement := /-- The origin of the harmonic oscillator
    $\dot x = \begin{bmatrix} 0 & 1 \\ -1 & 0 \end{bmatrix} x$ on $\mathbb{R}^2$
    (\cref{def:continuousLTI-toContinuousSystem}) is stable (\cref{def:continuousSystem-stable}).
    Its solutions exist for all $t \ge 0$ (\cref{thm:continuousLTV-isForwardCompleteOn}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~9.2.
  -/)
  (proof := /-- $V(x) = x_1^2 + x_2^2$ is positive definite and constant along solutions:
    $\dot V(x) = 2x_1x_2 - 2x_2x_1 = 0$. Apply \cref{thm:stable-of-lieDeriv-nonpos}. -/)]
lemma stable_rotation
    {U Y : Type*} [Fintype U] [Fintype Y] [DecidableEq U] {sys : ContinuousLTI (Fin 2) U Y ℝ}
    (hA : sys.A = !![0, 1; -1, 0]) :
    sys.zeroInput.Stable 0 := by
  have hV : ∀ x : Fin 2 → ℝ, HasFDerivAt (fun y : Fin 2 → ℝ => y 0 ^ 2 + y 1 ^ 2)
      ((2 * x 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 +
        (2 * x 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1) x := fun x => by
    simpa [Pi.add_def] using
      ((hasFDerivAt_apply (𝕜 := ℝ) 0 x).pow 2).add ((hasFDerivAt_apply (𝕜 := ℝ) 1 x).pow 2)
  refine stable_of_lieDeriv_nonpos (f := fun y => !![(0 : ℝ), 1; -1, 0] *ᵥ y)
    (V := fun y => y 0 ^ 2 + y 1 ^ 2) (fun t x => by simp [hA]) isOpen_univ (mem_univ _)
    (Matrix.toCLM !![(0 : ℝ), 1; -1, 0]).lipschitzWith.locallyLipschitz.locallyLipschitzOn
    (by fun_prop) (by simp) (fun x _ hx => ?_) fun x _ => ?_
  · by_contra h
    refine hx (funext fun i => ?_)
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  · refine le_of_eq ?_
    rw [lieDeriv, (hV x).fderiv]
    simp [dotProduct, Fin.sum_univ_two]
    ring

/-- The origin of the harmonic oscillator is not asymptotically stable.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 9.2. -/
@[blueprint "lem:not-locallyAsymptoticallyStable-rotation"
  (title := "The harmonic oscillator is not asymptotically stable")
  (latexEnv := "lemma")
  (statement := /-- The origin of the harmonic oscillator
    $\dot x = \begin{bmatrix} 0 & 1 \\ -1 & 0 \end{bmatrix} x$ on $\mathbb{R}^2$
    (\cref{def:continuousLTI-toContinuousSystem}) is not asymptotically stable
    (\cref{def:continuousSystem-locallyAsymptoticallyStable}). So stability does not imply
    asymptotic stability.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~9.2.
  -/)
  (proof := /-- The matrix has trace $0$, so it is not Hurwitz; a linear system is asymptotically
    stable only if its matrix is Hurwitz
    (\cref{thm:continuousLTI-locallyAsymptoticallyStable-iff-isHurwitz}). -/)]
lemma not_locallyAsymptoticallyStable_rotation
    {U Y : Type*} [Fintype U] [Fintype Y] [DecidableEq U] {sys : ContinuousLTI (Fin 2) U Y ℝ}
    (hA : sys.A = !![0, 1; -1, 0]) :
    ¬ sys.zeroInput.LocallyAsymptoticallyStable 0 := by
  rw [ContinuousLTI.locallyAsymptoticallyStable_iff_isHurwitz, hA, isHurwitz_fin_two_iff]
  simp

end Hierarchy

end LinearSystems
