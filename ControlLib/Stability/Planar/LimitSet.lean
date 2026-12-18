/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import ControlLib.Analysis.OmegaLimit
public import ControlLib.ODEs.PicardLindelof
public import ControlLib.Stability.Planar.Crossing
import all ControlLib.Stability.Planar.Crossing
public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Architect

/-!
# Limit sets of planar curves solving `ẋ = g(x)`
-/

@[expose] public section

-- these lemmas only serve the files that `import all` this one
set_option linter.privateModule false

open Filter Set Topology
open scoped NNReal Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The points near which `f` is `C¹` form an open set. -/
private lemma isOpen_setOf_contDiffAt (f : E → E) : IsOpen {x | ContDiffAt ℝ 1 f x} :=
  isOpen_iff_mem_nhds.2 fun _ hx => ContDiffAt.eventually hx (by simp)

/-- A field that is `C¹` near a compact set agrees on it with a bounded, globally Lipschitz
field. -/
private lemma exists_lipschitzWith_eqOn_of_contDiffAt [FiniteDimensional ℝ E]
    {f : E → E}
    {K : Set E}
    (hK : IsCompact K)
    (hf : ∀ x ∈ K, ContDiffAt ℝ 1 f x) :
    ∃ (g : E → E) (L : ℝ≥0) (B : ℝ),
      ContDiff ℝ 1 g ∧ LipschitzWith L g ∧ (∀ x, ‖g x‖ ≤ B) ∧ EqOn g f K := by
  -- Multiply `f` by a smooth cutoff `χ` that is `1` on `K` and vanishes outside a compact set `C`
  -- on which `f` is still `C¹`. The product is `C¹` with compact support, so it is bounded and
  -- Lipschitz.
  obtain ⟨C, hC, hKC, hCU⟩ := exists_compact_between hK (isOpen_setOf_contDiffAt f) hf
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := 1) 𝓘(ℝ, E)
    isOpen_interior.isClosed_compl hK.isClosed (disjoint_compl_left_iff_subset.2 hKC)
  have hsupp : tsupport (fun x => χ x • f x) ⊆ C := by
    refine closure_minimal (fun x hx => ?_) hC.isClosed
    by_contra h
    exact hx (by simp [hχ0 fun h' => h (interior_subset h')])
  have hcomp : HasCompactSupport fun x => χ x • f x := hC.of_isClosed_subset isClosed_closure hsupp
  have hsmooth : ContDiff ℝ 1 fun x => χ x • f x := by
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x ∈ C
    · exact χ.contMDiff.contDiff.contDiffAt.smul (hCU hx)
    · refine contDiffAt_const (c := (0 : E)).congr_of_eventuallyEq ?_
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hx] with y hy
      exact image_eq_zero_of_notMem_tsupport (f := fun x => χ x • f x) fun h => hy (hsupp h)
  obtain ⟨L, hL⟩ := hsmooth.lipschitzWith_of_hasCompactSupport hcomp one_ne_zero
  obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuous hsmooth.continuous
  exact ⟨_, L, B, hsmooth, hL, hB, fun x hx => by simp [hχ1 hx]⟩

section Solutions

variable {g : E → E} {L : ℝ≥0}

/-- Through every point passes a solution defined for all time. -/
private lemma exists_forall_hasDerivAt [CompleteSpace E]
    (hg : LipschitzWith L g)
    (t₀ : ℝ)
    (p : E) :
    ∃ x : ℝ → E, x t₀ = p ∧ ∀ t, HasDerivAt x (g (x t)) t := by
  -- Solve forward from `p` with the field `g`, and with the field `-g`. The second solution, run
  -- backward, solves `ẋ = g(x)` on `(-∞, 0]`. The two fit together at time `0`, where they have the
  -- same value and the same one-sided derivatives. A time shift moves the initial time to `t₀`.
  obtain ⟨α, hα0, hα, -⟩ := exists_isIntegralCurveOn_Ici (f := fun _ => g)
    (hg.continuous.comp continuous_snd) (fun _ => hg) 0 p
  obtain ⟨β, hβ0, hβ, -⟩ := exists_isIntegralCurveOn_Ici (f := fun _ => -g)
    (hg.neg.continuous.comp continuous_snd) (fun _ => hg.neg) 0 p
  have hβ' t (ht : t ∈ Iic (0 : ℝ)) :
      HasDerivWithinAt (fun t => β (-t)) (g (β (-t))) (Iic 0) t := by
    have := (hβ (-t) (by simpa using ht)).scomp t (hasDerivWithinAt_neg t (Iic 0))
      fun s hs => by simpa using hs
    simpa [Function.comp_def] using this
  set x : ℝ → E := fun t => if 0 ≤ t then α t else β (-t) with hx
  have hxα : EqOn x α (Ici 0) := fun t ht => ite_eq_left ht
  have hxβ : EqOn x (fun t => β (-t)) (Iic 0) := fun t ht => by
    rcases (show t ≤ 0 from ht).eq_or_lt with rfl | h
    · simp [hx, hα0, hβ0]
    · exact ite_eq_right h.not_ge
  have hsol t : HasDerivAt x (g (x t)) t := by
    have hright (ht : t ∈ Ici (0 : ℝ)) : HasDerivWithinAt x (g (x t)) (Ici 0) t := by
      rw [hxα ht]; exact (hα t ht).congr_of_mem hxα ht
    have hleft (ht : t ∈ Iic (0 : ℝ)) : HasDerivWithinAt x (g (x t)) (Iic 0) t := by
      rw [hxβ ht]; exact (hβ' t ht).congr_of_mem hxβ ht
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · exact (hleft ht.le).hasDerivAt (Iic_mem_nhds ht)
    · have := (hright self_mem_Ici).union (hleft self_mem_Iic)
      rwa [Ici_union_Iic, hasDerivWithinAt_univ] at this
    · exact (hright ht.le).hasDerivAt (Ici_mem_nhds ht)
  exact ⟨fun t => x (t - t₀), by simp [hx, hα0], fun t => (hsol (t - t₀)).comp_sub_const t t₀⟩

/-- Two solutions separate at most exponentially, forward and backward in time. -/
private lemma dist_le_mul_exp_of_hasDerivAt
    (hg : LipschitzWith L g)
    {x y : ℝ → E}
    (hx : ∀ t, HasDerivAt x (g (x t)) t)
    (hy : ∀ t, HasDerivAt y (g (y t)) t)
    (s t : ℝ) :
    dist (x t) (y t) ≤ dist (x s) (y s) * Real.exp (L * |t - s|) := by
  rcases le_total s t with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 h)]
    exact dist_le_of_trajectories_ODE (v := fun _ => g) (fun _ => hg)
      (fun r _ => (hx r).continuousAt.continuousWithinAt) (fun r _ => (hx r).hasDerivWithinAt)
      (fun r _ => (hy r).continuousAt.continuousWithinAt) (fun r _ => (hy r).hasDerivWithinAt)
      le_rfl t ⟨h, le_rfl⟩
  · -- run time backward
    have hrev {z : ℝ → E} (hz : ∀ t, HasDerivAt z (g (z t)) t) (r : ℝ) :
        HasDerivAt (fun r => z (-r)) ((-g) (z (-r))) r := by
      simpa [Function.comp_def] using (hz (-r)).scomp r (hasDerivAt_neg r)
    have := dist_le_of_trajectories_ODE (v := fun _ => -g) (a := -s) (b := -t) (fun _ => hg.neg)
      (fun r _ => (hrev hx r).continuousAt.continuousWithinAt)
      (fun r _ => (hrev hx r).hasDerivWithinAt)
      (fun r _ => (hrev hy r).continuousAt.continuousWithinAt)
      (fun r _ => (hrev hy r).hasDerivWithinAt) le_rfl (-t) ⟨neg_le_neg h, le_rfl⟩
    rw [abs_of_nonpos (sub_nonpos.2 h)]
    simpa [neg_add_eq_sub] using this

/-- Solutions that meet at one time, up to a time shift, are shifts of each other. -/
private lemma eq_comp_add_of_hasDerivAt
    (hg : LipschitzWith L g)
    {x y : ℝ → E}
    (hx : ∀ t, HasDerivAt x (g (x t)) t)
    (hy : ∀ t, HasDerivAt y (g (y t)) t)
    {s t : ℝ}
    (h : x s = y t)
    (r : ℝ) :
    x (s + r) = y (t + r) := by
  have hshift {z : ℝ → E} (hz : ∀ t, HasDerivAt z (g (z t)) t) (c r : ℝ) :
      HasDerivAt (fun r => z (c + r)) (g (z (c + r))) r := (hz (c + r)).comp_const_add c r
  have := dist_le_mul_exp_of_hasDerivAt hg (hshift hx s) (hshift hy t) 0 r
  simpa [h] using this

/-- **The ω-limit set of a solution is invariant**, forward and backward in time. -/
private lemma mem_omegaLimitSet_of_hasDerivAt
    (hg : LipschitzWith L g)
    {x y : ℝ → E}
    (hx : ∀ t, HasDerivAt x (g (x t)) t)
    (hy : ∀ t, HasDerivAt y (g (y t)) t)
    {s : ℝ}
    (hs : y s ∈ omegaLimitSet x)
    (t : ℝ) :
    y t ∈ omegaLimitSet x := by
  -- At arbitrarily large times `r`, the point `x r` is close to `y s`. The solutions through these
  -- two points stay close over the fixed time `t - s`, so `x (r + t - s)` is close to `y t`.
  rw [mem_omegaLimitSet_iff] at hs ⊢
  intro U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  have hexp := Real.exp_pos (L * |t - s|)
  have hfreq := hs _ (Metric.ball_mem_nhds _ (div_pos hε hexp))
  rw [frequently_atTop] at hfreq ⊢
  intro T
  obtain ⟨r, hr, hr'⟩ := hfreq (T + |t - s|)
  refine ⟨t + (r - s), by linarith [neg_abs_le (t - s)], hball ?_⟩
  calc dist (x (t + (r - s))) (y t)
      ≤ dist (x (s + (r - s))) (y s) * Real.exp (L * |t - s|) :=
        dist_le_mul_exp_of_hasDerivAt hg (x := fun t => x (t + (r - s)))
          (fun t => (hx _).comp_add_const t (r - s)) hy s t
    _ < ε := by rw [add_sub_cancel]; exact (lt_div_iff₀ hexp).1 hr'

/-- **A transversal section at a point that is not an equilibrium.** In the plane, if `g z ≠ 0`
there are coordinates centred at `z` in which every solution moves upward near `z` with bounded
velocity. -/
private lemma exists_section [FiniteDimensional ℝ E]
    (hE : Module.finrank ℝ E = 2)
    (hg : Continuous g)
    {B : ℝ}
    (hB : ∀ x, ‖g x‖ ≤ B)
    {z : E}
    (hz : g z ≠ 0) :
    ∃ (A : E ≃L[ℝ] ℂ) (δ M : ℝ), 0 < δ ∧ (∀ x, ‖A (g x)‖ ≤ M) ∧
      ∀ x, ‖A (x - z)‖ ≤ δ → 1 / 2 ≤ (A (g x)).im := by
  -- Choose linear coordinates `A` in which `g z` becomes the vertical unit vector `i`. By
  -- continuity the vertical component of the field stays above `1 / 2` near `z`.
  have A₀ : E ≃L[ℝ] ℂ := .ofFinrankEq (by rw [hE, Complex.finrank_real_complex])
  obtain ⟨A₁, hA₁⟩ := SeparatingDual.exists_continuousLinearEquiv_apply_eq (R := ℝ)
    (x := A₀ (g z)) (y := Complex.I) (by simpa using hz) Complex.I_ne_zero
  set A := A₀.trans A₁ with hA
  have hcont : ContinuousAt (fun w : ℂ => (A (g (z + A.symm w))).im) 0 := by fun_prop
  have hev : ∀ᶠ w : ℂ in 𝓝 0, 1 / 2 < (A (g (z + A.symm w))).im :=
    hcont.eventually_const_lt (by simp [show A (g z) = Complex.I from hA₁]; norm_num)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine ⟨A, δ / 2, ‖(A : E →L[ℝ] ℂ)‖ * B, half_pos hδ, fun x => ?_, fun x hx => ?_⟩
  · exact ((A : E →L[ℝ] ℂ).le_opNorm _).trans (by gcongr; exact hB x)
  · have := hball (A (x - z)) (by rw [mem_ball_zero_iff]; linarith)
    simpa using this.le

/-- A solution passing close to the centre of a section crosses it soon before or after. -/
private lemma exists_mem_section {A : E ≃L[ℝ] ℂ} {δ M κ : ℝ} {z : E}
    (hM : ∀ x, ‖A (g x)‖ ≤ M)
    (hup : ∀ x, ‖A (x - z)‖ ≤ δ → 1 / 2 ≤ (A (g x)).im)
    (hκ : 0 < κ) (hκδ : κ * (1 + 2 * M) ≤ δ) {x : ℝ → E}
    (hx : ∀ t, HasDerivAt x (g (x t)) t) {t : ℝ} (ht : ‖A (x t - z)‖ < κ) :
    ∃ t', |t' - t| ≤ 2 * κ ∧ (A (x t' - z)).im = 0 ∧ ‖A (x t' - z)‖ ≤ κ * (1 + 2 * M) := by
  simpa using exists_im_eq_zero_of_dist_lt (γ := fun t => A (x t - z)) (y := 0)
    (fun t => (A : E →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt t ((hx t).sub_const z))
    (fun t => hM (x t)) (fun t => hup (x t)) rfl hκ (by simpa using hκδ) (by simpa using ht)

/-- The ω-limit set of an injective solution meets a section at most once. -/
private lemma eq_of_mem_section {A : E ≃L[ℝ] ℂ} {δ M : ℝ} {z : E}
    (hg : Continuous g)
    (hM : ∀ x, ‖A (g x)‖ ≤ M)
    (hup : ∀ x, ‖A (x - z)‖ ≤ δ → 1 / 2 ≤ (A (g x)).im) {x : ℝ → E}
    (hx : ∀ t, HasDerivAt x (g (x t)) t) (hinj : Function.Injective x) {p q : E}
    (hp : p ∈ omegaLimitSet x) (hq : q ∈ omegaLimitSet x)
    (hp0 : (A (p - z)).im = 0) (hq0 : (A (q - z)).im = 0)
    (hpδ : ‖A (p - z)‖ < δ) (hqδ : ‖A (q - z)‖ < δ) : p = q := by
  have hmap {p : E} (hp : p ∈ omegaLimitSet x) :
      MapClusterPt (A (p - z)) atTop fun t => A (x t - z) :=
    MapClusterPt.continuousAt_comp (f := fun p => A (p - z)) (by fun_prop) hp
  have := eq_of_mapClusterPt_of_injective (γ := fun t => A (x t - z))
    (fun t => (A : E →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt t ((hx t).sub_const z))
    (A.continuous.comp (hg.comp (continuous_iff_continuousAt.2 fun t => (hx t).continuousAt)))
    (fun s t h => hinj (sub_left_injective (A.injective h)))
    (fun t => hM (x t)) (fun t => hup (x t)) hp0 hq0 hpδ hqδ (hmap hp) (hmap hq)
  exact sub_left_injective (A.injective this)

/-- A solution that takes a value twice is periodic. -/
private lemma periodic_of_hasDerivAt
    (hg : LipschitzWith L g)
    {x : ℝ → E}
    (hx : ∀ t, HasDerivAt x (g (x t)) t)
    {s t : ℝ}
    (h : x s = x t) :
    Function.Periodic x (t - s) := fun r => by
  have := eq_comp_add_of_hasDerivAt hg hx hx h (r - s)
  rw [add_sub_cancel] at this
  rw [this]
  congr 1
  ring

/-- A solution that is not injective has a positive period. -/
private lemma exists_periodic_of_not_injective
    (hg : LipschitzWith L g)
    {x : ℝ → E}
    (hx : ∀ t, HasDerivAt x (g (x t)) t)
    (hinj : ¬ Function.Injective x) :
    ∃ T > 0, Function.Periodic x T := by
  obtain ⟨s, t, hst, hne⟩ := Function.not_injective_iff.1 hinj
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨t - s, sub_pos.2 h, periodic_of_hasDerivAt hg hx hst⟩
  · exact ⟨s - t, sub_pos.2 h, periodic_of_hasDerivAt hg hx hst.symm⟩

omit [NormedSpace ℝ E] in
/-- The ω-limit set of a solution staying in a compact set is connected. -/
private lemma eq_empty_of_disjoint_isCompact {x : ℝ → E} (hcont : Continuous x) {C : Set E}
    (hC : IsCompact C) {t₀ : ℝ} (hxC : ∀ t ≥ t₀, x t ∈ C) {P Q : Set E}
    (hP : IsCompact P) (hQ : IsCompact Q) (hPQ : Disjoint P Q) (hsub : omegaLimitSet x = P ∪ Q)
    (hne : P.Nonempty) : Q = ∅ := by
  -- Otherwise put `P` and `Q` in disjoint open sets `U` and `V`. From some time `T` on, the
  -- solution stays in `U ∪ V`. It visits both sets after `T`, since it comes close to each of its
  -- limit points. This contradicts the connectedness of `x [T, ∞)`.
  by_contra! hQne
  obtain ⟨U, V, hU, hV, hPU, hQV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact hP hQ hPQ
  have hev : ∀ᶠ t in atTop, x t ∈ U ∪ V :=
    tendsto_nhdsSet_of_omegaLimitSet_subset hC ((eventually_ge_atTop t₀).mono hxC) hsub.subset
      ((hU.union hV).mem_nhdsSet.2 (union_subset_union hPU hQV))
  obtain ⟨T, hT⟩ := eventually_atTop.1 hev
  have hvisit {R W : Set E} (hR : R.Nonempty) (hRsub : R ⊆ omegaLimitSet x) (hW : IsOpen W)
      (hRW : R ⊆ W) : (x '' Ici T ∩ W).Nonempty := by
    obtain ⟨p, hp⟩ := hR
    obtain ⟨t, ht, ht'⟩ := ((mem_omegaLimitSet_iff.1 (hRsub hp) W (hW.mem_nhds (hRW hp))
      ).and_eventually (eventually_ge_atTop T)).exists
    exact ⟨x t, mem_image_of_mem x ht', ht⟩
  obtain ⟨y, -, hyU, hyV⟩ := (isPreconnected_Ici.image x hcont.continuousOn) U V hU hV
    (image_subset_iff.2 hT) (hvisit hne (hsub ▸ subset_union_left) hU hPU)
    (hvisit hQne (hsub ▸ subset_union_right) hV hQV)
  exact disjoint_left.1 hUV hyU hyV

/-- **Poincaré–Bendixson for a globally Lipschitz field.** In the plane, let a solution stay in a
compact set. If its ω-limit set contains no equilibrium, it is the orbit of a solution that takes
some value twice. -/
private lemma exists_range_eq_omegaLimitSet [FiniteDimensional ℝ E]
    (hE : Module.finrank ℝ E = 2)
    (hg : LipschitzWith L g)
    {B : ℝ}
    (hB : ∀ x, ‖g x‖ ≤ B)
    {x : ℝ → E}
    (hx : ∀ t, HasDerivAt x (g (x t)) t)
    {C : Set E}
    (hC : IsCompact C)
    {t₀ : ℝ}
    (hxC : ∀ t ≥ t₀, x t ∈ C)
    (h_eq : ∀ p ∈ omegaLimitSet x, g p ≠ 0) :
    ∃ ψ : ℝ → E, (∀ t, HasDerivAt ψ (g (ψ t)) t) ∧ ¬ Function.Injective ψ ∧
      range ψ = omegaLimitSet x := by
  -- If `x` takes a value twice it is periodic, and it is its own limit set. Otherwise take a
  -- solution `ψ` inside the limit set `ω(x)`. An injective solution has at most one limit point on
  -- a transversal section, and this is used twice.
  -- * Near one of its own limit points `ψ` crosses a section again and again. All the crossings are
  --   limit points of `x`, so they coincide: `ψ` is periodic.
  -- * Take a section at a point of the orbit of `ψ`. The solution through a nearby limit point of
  --   `x` crosses it too, at the same point, so it is `ψ`: near the orbit of `ψ`, the limit set is
  --   that orbit.
  -- Since `ω(x)` is connected, it is the orbit of `ψ`.
  have hcont {y : ℝ → E} (hy : ∀ t, HasDerivAt y (g (y t)) t) : Continuous y :=
    continuous_iff_continuousAt.2 fun t => (hy t).continuousAt
  by_cases hinj : Function.Injective x
  swap
  · -- a periodic solution is its own limit set
    obtain ⟨T, hT, hper⟩ := exists_periodic_of_not_injective hg hx hinj
    refine ⟨x, hx, hinj, subset_antisymm ?_ ?_⟩
    · rintro _ ⟨t, rfl⟩
      rw [mem_omegaLimitSet_iff]
      intro U hU
      rw [frequently_atTop]
      intro a
      obtain ⟨n, hn⟩ := exists_nat_ge ((a - t) / T)
      refine ⟨t + n * T, by rw [div_le_iff₀ hT] at hn; linarith, ?_⟩
      rw [(hper.nat_mul n) t]
      exact mem_of_mem_nhds hU
    · exact omegaLimitSet_subset_of_eventually_mem
        (hper.compact_of_continuous hT.ne' (hcont hx)).isClosed (.of_forall mem_range_self)
  -- Step 1: a solution `ψ` in the limit set
  have hbdd : Bornology.IsBounded (x '' Ici t₀) := hC.isBounded.subset (image_subset_iff.2 hxC)
  have hωcomp : IsCompact (omegaLimitSet x) := isCompact_omegaLimitSet_of_isBounded hbdd
  obtain ⟨y, hy⟩ := nonempty_omegaLimitSet_of_isBounded hbdd
  obtain ⟨ψ, hψ0, hψ⟩ := exists_forall_hasDerivAt hg 0 y
  have hψω t : ψ t ∈ omegaLimitSet x :=
    mem_omegaLimitSet_of_hasDerivAt hg hx hψ (s := 0) (hψ0 ▸ hy) t
  have hnear (A : E ≃L[ℝ] ℂ) (z : E) {κ : ℝ} (hκ : 0 < κ) : ∀ᶠ p in 𝓝 z, ‖A (p - z)‖ < κ :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using hκ)
  -- Step 2: `ψ` crosses a section at one of its own limit points twice, at the same point
  have hψinj : ¬ Function.Injective ψ := by
    intro hinjψ
    obtain ⟨z, hz, hzψ⟩ := hωcomp.exists_mapClusterPt_of_frequently
      (Eventually.of_forall (f := atTop) hψω).frequently
    obtain ⟨A, δ, M, hδ, hM, hup⟩ := exists_section hE hg.continuous hB (h_eq z hz)
    obtain ⟨κ, hκ, hκδ⟩ := exists_pos_mul_lt hδ (1 + 2 * M)
    rw [mul_comm] at hκδ
    have hcross T : ∃ t > T, (A (ψ t - z)).im = 0 ∧ ‖A (ψ t - z)‖ < δ := by
      obtain ⟨t, ht, htT⟩ := ((mapClusterPt_iff_frequently.1 hzψ _ (hnear A z hκ)).and_eventually
        (eventually_gt_atTop (T + 2 * κ))).exists
      obtain ⟨t', htt', h0, hle⟩ := exists_mem_section hM hup hκ hκδ.le hψ ht
      exact ⟨t', by linarith [(abs_le.1 htt').1], h0, hle.trans_lt hκδ⟩
    obtain ⟨t₁, -, ht₁0, ht₁δ⟩ := hcross 0
    obtain ⟨t₂, ht₁₂, ht₂0, ht₂δ⟩ := hcross t₁
    exact ht₁₂.ne (hinjψ (eq_of_mem_section hg.continuous hM hup hx hinj (hψω t₁) (hψω t₂)
      ht₁0 ht₂0 ht₁δ ht₂δ))
  refine ⟨ψ, hψ, hψinj, ?_⟩
  -- Step 3: limit points of `x` close to the orbit of `ψ` lie on it
  have hlocal : ∀ p ∈ range ψ, ∀ᶠ q in 𝓝 p, q ∈ omegaLimitSet x → q ∈ range ψ := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨A, δ, M, hδ, hM, hup⟩ := exists_section hE hg.continuous hB (h_eq _ (hψω t))
    obtain ⟨κ, hκ, hκδ⟩ := exists_pos_mul_lt hδ (1 + 2 * M)
    rw [mul_comm] at hκδ
    filter_upwards [hnear A (ψ t) hκ] with q hq hqω
    -- the solution `χ` through `q` crosses the section at a limit point of `x`, that is, at `ψ t`
    obtain ⟨χ, hχ0, hχ⟩ := exists_forall_hasDerivAt hg 0 q
    obtain ⟨t', -, h0, hle⟩ := exists_mem_section hM hup hκ hκδ.le hχ (t := 0) (by rwa [hχ0])
    have hmeet : χ t' = ψ t := eq_of_mem_section hg.continuous hM hup hx hinj
      (mem_omegaLimitSet_of_hasDerivAt hg hx hχ (s := 0) (hχ0 ▸ hqω) t') (hψω t) h0 (by simp)
      (hle.trans_lt hκδ) (by simpa using hδ)
    have hshift := eq_comp_add_of_hasDerivAt hg hχ hψ hmeet (-t')
    rw [add_neg_cancel, hχ0] at hshift
    exact ⟨_, hshift.symm⟩
  -- Step 4: so the limit set is the union of two disjoint compact sets, the orbit of `ψ` and the
  -- part outside an open set `W` around that orbit. By connectedness the second one is empty.
  set W := interior {q | q ∈ omegaLimitSet x → q ∈ range ψ}
  have hψW : range ψ ⊆ W := fun p hp => mem_interior_iff_mem_nhds.2 (hlocal p hp)
  have hWψ {q : E} (hq : q ∈ omegaLimitSet x) (hqW : q ∈ W) : q ∈ range ψ := interior_subset hqW hq
  have hsplit : omegaLimitSet x = range ψ ∪ omegaLimitSet x \ W :=
    subset_antisymm (fun p hp => (em (p ∈ W)).imp (hWψ hp) fun h => ⟨hp, h⟩)
      (union_subset (range_subset_iff.2 hψω) sdiff_subset)
  obtain ⟨T, hT, hper⟩ := exists_periodic_of_not_injective hg hψ hψinj
  have hempty : omegaLimitSet x \ W = ∅ :=
    eq_empty_of_disjoint_isCompact (hcont hx) hC hxC
    (hper.compact_of_continuous hT.ne' (hcont hψ)) (hωcomp.diff isOpen_interior)
    (disjoint_left.2 fun p hp hp' => hp'.2 (hψW hp)) hsplit (range_nonempty ψ)
  rw [hsplit, hempty, union_empty]

end Solutions
