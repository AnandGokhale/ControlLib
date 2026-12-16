/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import ControlLib.Stability.Planar.Defs
public import ControlLib.Stability.Planar.LimitSet
public import ControlLib.Stability.Planar.Transfer
import all ControlLib.Stability.Planar.EnclosedRegion
import all ControlLib.Stability.Planar.LimitSet
import all ControlLib.Stability.Planar.Transfer
import all ControlLib.Stability.Planar.WindingIntegral
import all ControlLib.Stability.Planar.ZeroIndex
public import ControlLib.Stability.Continuous.Linearization
public import ControlLib.Analysis.OmegaLimit
public import ControlLib.LinearSystems.Stability.DefsStability
public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Architect

/-!
# Periodic orbits of planar systems

Existence and absence of periodic orbits for an autonomous system `ẋ = f(x)` in the plane.

## Main declarations

* `ContinuousSystem.isPeriodicOrbit_omegaLimitSet` — the Poincaré–Bendixson theorem.
* `ContinuousSystem.exists_isPeriodicOrbit_of_forall_ne_zero`,
  `ContinuousSystem.exists_isPeriodicOrbit_of_repelling_equilibrium` — the Poincaré–Bendixson
  criterion.
* `ContinuousSystem.not_isPeriodicOrbit_of_divergence` — the Bendixson criterion.
* `equilibriumIndex_of_det_pos`, `equilibriumIndex_of_det_neg`, `fieldIndex_eq_sum` — the index of
  an equilibrium and of a closed curve.
* `ContinuousSystem.exists_equilibrium_enclosedBy`,
  `ContinuousSystem.ncard_equilibria_enclosedBy` — a periodic orbit encloses equilibria.
-/

@[expose] public section

open Filter Set Topology LinearSystems
open scoped NNReal

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace ContinuousSystem

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {s : ContinuousSystem E Unit Y} {f : E → E}

/-- A nonconstant solution that takes a value twice traces a periodic orbit. -/
private lemma isPeriodicOrbit_range {g : E → E} {L : ℝ≥0} (hF : ∀ t x, s.F t x () = f x)
    (hg : LipschitzWith L g) {ψ : ℝ → E} (hψ : ∀ t, HasDerivAt ψ (g (ψ t)) t)
    (hgf : ∀ t, g (ψ t) = f (ψ t)) (h_ne : g (ψ 0) ≠ 0) (hψinj : ¬ Function.Injective ψ) :
    s.IsPeriodicOrbit (range ψ) := by
  /- A solution that takes a value twice is periodic. The minimal period `T` is the first time after
  `0` at which `ψ` returns to `ψ 0`; it is positive because the velocity at `ψ 0` is not zero. If
  `ψ a = ψ b` with `0 ≤ a < b < T`, then `b - a` would be a shorter period. -/
  have hcont : Continuous ψ := continuous_iff_continuousAt.2 fun t => (hψ t).continuousAt
  obtain ⟨T₀, hT₀, hper₀⟩ := exists_periodic_of_not_injective hg hψ hψinj
  -- the velocity is not zero, so `ψ` does not return to `ψ 0` before some time `η > 0`
  obtain ⟨η, hη, hη'⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' zero_lt_one).1
    (nhdsGT_le_nhdsNE 0 ((hψ 0).eventually_ne h_ne))
  -- the set of return times is closed, so it has a least element `T`
  set returnTimes := Ici η ∩ {t | ψ t = ψ 0}
  have hreturn {t : ℝ} (ht : 0 < t) (h : ψ t = ψ 0) : t ∈ returnTimes :=
    ⟨not_lt.1 fun h' => hη' ⟨ht, h'⟩ h, h⟩
  have hclosed : IsClosed returnTimes := isClosed_Ici.inter (isClosed_eq hcont continuous_const)
  have hbdd : BddBelow returnTimes := ⟨η, fun t ht => ht.1⟩
  obtain ⟨hηT, hψT⟩ := hclosed.csInf_mem ⟨T₀, hreturn hT₀ (by simpa using hper₀ 0)⟩ hbdd
  set T := sInf returnTimes
  -- no value is taken twice before time `T`
  have hinj {a b : ℝ} (ha : 0 ≤ a) (hb : b < T) (hab : a < b) : ψ a ≠ ψ b := fun h => by
    have : T ≤ b - a := csInf_le hbdd
      (hreturn (sub_pos.2 hab) (by simpa using periodic_of_hasDerivAt hg hψ h 0))
    linarith
  refine ⟨ψ, T, ⟨?_, hη.trans_le hηT, ?_, fun a ha b hb h => ?_⟩, rfl⟩
  · have hv (t : ℝ) : s.vectorField (fun _ => ()) t (ψ t) = g (ψ t) :=
      (hF t (ψ t)).trans (hgf t).symm
    refine isTrajectoryOn_of_isIntegralCurveOn (fun t _ => ?_) fun a b _ _ => ?_
    · rw [hv]; exact (hψ t).hasDerivWithinAt
    · simp only [hv]; exact (hg.continuous.comp hcont).intervalIntegrable a b
  · simpa using periodic_of_hasDerivAt hg hψ (s := 0) (t := T) hψT.symm
  · rcases lt_trichotomy a b with h' | h' | h'
    · exact absurd h (hinj ha.1 hb.2 h')
    · exact h'
    · exact absurd h.symm (hinj hb.1 ha.2 h')

/-- A trajectory on `[t₀, ∞)` in a set where `f` agrees with a globally Lipschitz field extends to
a solution of that field for all time. -/
private lemma IsTrajectoryOn.exists_eqOn_forall_hasDerivAt {g : E → E} {L : ℝ≥0}
    (hF : ∀ t x, s.F t x () = f x) (hg : LipschitzWith L g) {K : Set E} (hgf : EqOn g f K)
    {t₀ : ℝ} {φ : ℝ → E} (hφ : s.IsTrajectoryOn (fun _ => ()) φ (Ici t₀))
    (hφK : ∀ t ≥ t₀, φ t ∈ K) :
    ∃ x : ℝ → E, (∀ t, HasDerivAt x (g (x t)) t) ∧ EqOn φ x (Ici t₀) := by
  have hφc : ContinuousOn φ (Ici t₀) := hφ.continuousOn ordConnected_Ici
  have hv t (ht : t ∈ Ici t₀) : s.vectorField (fun _ => ()) t (φ t) = g (φ t) :=
    (hF t (φ t)).trans (hgf (hφK t ht)).symm
  have hcurve := hφ.isIntegralCurveOn ordConnected_Ici
    ((hg.continuous.comp_continuousOn hφc).congr hv)
  obtain ⟨x, hx0, hx⟩ := exists_forall_hasDerivAt hg t₀ (φ t₀)
  refine ⟨x, hx, fun t ht => ?_⟩
  exact ODE_solution_unique (v := fun _ => g) (fun _ => hg) (hφc.mono Icc_subset_Ici_self)
    (fun r hr => hv r hr.1 ▸ (hcurve r hr.1).mono (Ici_subset_Ici.2 hr.1))
    (fun r _ => (hx r).continuousAt.continuousWithinAt) (fun r _ => (hx r).hasDerivWithinAt)
    hx0.symm ⟨ht, le_rfl⟩

/-- **Poincaré–Bendixson theorem.** In the plane, let a trajectory of `ẋ = f(x)` stay in a compact
set. If its ω-limit set contains no equilibrium, then its ω-limit set is a periodic orbit.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), Section 2.6. -/
@[blueprint "thm:continuousSystem-poincareBendixson"
  (title := "Poincar\\'e--Bendixson theorem")
  (statement := /-- Let $\dim E = 2$, let $K \subseteq E$ be compact and let $f$ be continuously
    differentiable near every point of $K$. Let $\varphi$ be a trajectory of $\dot x = f(x)$ on
    $[t_0, \infty)$ with values in $K$. If $f(x) \neq 0$ for every $x$ in the $\omega$-limit set
    $\omega(\varphi)$ (\cref{def:omegaLimitSet}), then $\omega(\varphi)$ is a periodic orbit
    (\cref{def:continuousSystem-isPeriodicOrbit}).
    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), Section~2.6. -/)]
theorem isPeriodicOrbit_omegaLimitSet
    (hE : Module.finrank ℝ E = 2)
    (hF : ∀ t x, s.F t x () = f x)
    {K : Set E}
    (hK : IsCompact K)
    (hf : ∀ x ∈ K, ContDiffAt ℝ 1 f x)
    {t₀ : ℝ}
    {φ : ℝ → E}
    (hφ : s.IsTrajectoryOn (fun _ => ()) φ (Ici t₀))
    (hφK : ∀ t ≥ t₀, φ t ∈ K)
    (h_eq : ∀ x ∈ omegaLimitSet φ, f x ≠ 0) :
    s.IsPeriodicOrbit (omegaLimitSet φ) := by
  /- Outside `K` the field may be changed, so assume that it is bounded and globally Lipschitz, and
  that the trajectory is part of a solution `x` for all time. Then the ω-limit set is the image of
  a solution `ψ` that takes some value twice, and such a solution is periodic. -/
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  obtain ⟨g, L, B, -, hg, hB, hgf⟩ := exists_lipschitzWith_eqOn_of_contDiffAt hK hf
  obtain ⟨x, hx, hφx⟩ := hφ.exists_eqOn_forall_hasDerivAt hF hg hgf hφK
  have hω : omegaLimitSet φ = omegaLimitSet x := by
    have : φ =ᶠ[atTop] x := (eventually_ge_atTop t₀).mono hφx
    simp only [omegaLimitSet, MapClusterPt, Filter.map_congr this]
  rw [hω] at h_eq ⊢
  have hxK t (ht : t ≥ t₀) : x t ∈ K := hφx ht ▸ hφK t ht
  -- the limit set lies in `K`, so `g = f` on it, and `g` has no zero there
  have hωK : omegaLimitSet x ⊆ K := omegaLimitSet_subset_of_eventually_mem hK.isClosed
    ((eventually_ge_atTop t₀).mono hxK)
  have h_ne p (hp : p ∈ omegaLimitSet x) : g p ≠ 0 := hgf (hωK hp) ▸ h_eq p hp
  obtain ⟨ψ, hψ, hψinj, hψω⟩ := exists_range_eq_omegaLimitSet hE hg hB hx hK hxK h_ne
  have hmem t : ψ t ∈ omegaLimitSet x := hψω ▸ mem_range_self t
  exact hψω ▸ isPeriodicOrbit_range hF hg hψ (fun t => hgf (hωK (hmem t))) (h_ne _ (hmem 0)) hψinj

/-- From every point of a compact forward invariant set starts a trajectory that stays in it for
all forward time. -/
private lemma IsForwardInvariant.exists_isTrajectoryOn_Ici
    (hF : ∀ t x, s.F t x () = f x) {M : Set E} (hM : IsCompact M)
    (hM_inv : s.IsForwardInvariant (fun _ => ()) M) (hf : ∀ x ∈ M, ContDiffAt ℝ 1 f x) {p : E}
    (hp : p ∈ M) :
    ∃ φ : ℝ → E, s.IsTrajectoryOn (fun _ => ()) φ (Ici 0) ∧ φ 0 = p ∧ ∀ t ≥ 0, φ t ∈ M := by
  -- a trajectory that cannot leave a compact set exists for all forward time
  have hcomplete := isForwardCompleteOn_of_mapsTo_isCompact hF (isOpen_setOf_contDiffAt f)
    (locallyLipschitzOn_of_contDiffAt fun _ hx => hx) hM hf Subset.rfl (t₀ := 0)
    fun t₁ x hx hx0 _ => hM_inv 0 t₁ x hx hx0
  obtain ⟨φ, hφ, hφ0⟩ := hcomplete.exists_isTrajectoryOn hp
  exact ⟨φ, hφ, hφ0, hφ.mapsTo_of_isForwardInvariant hM_inv (hφ0 ▸ hp)⟩

/-- **Poincaré–Bendixson criterion**, no equilibrium. In the plane, a nonempty compact forward
invariant set without equilibria contains a periodic orbit.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), Lemma 2.1. -/
@[blueprint "thm:continuousSystem-poincareBendixson-criterion"
  (title := "Poincar\\'e--Bendixson criterion, no equilibrium")
  (statement := /-- Let $\dim E = 2$ and let $M \subseteq E$ be nonempty, compact and forward
    invariant (\cref{def:continuousSystem-isForwardInvariant}) for $\dot x = f(x)$, with $f$
    continuously differentiable near every point of $M$. If $f(x) \neq 0$ for every $x \in M$, then
    $M$ contains a periodic orbit (\cref{def:continuousSystem-isPeriodicOrbit}).
    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), Lemma~2.1. -/)]
theorem exists_isPeriodicOrbit_of_forall_ne_zero
    (hE : Module.finrank ℝ E = 2)
    (hF : ∀ t x, s.F t x () = f x)
    {M : Set E}
    (hM : IsCompact M)
    (hM_ne : M.Nonempty)
    (hM_inv : s.IsForwardInvariant (fun _ => ()) M)
    (hf : ∀ x ∈ M, ContDiffAt ℝ 1 f x)
    (h_eq : ∀ x ∈ M, f x ≠ 0) :
    ∃ Γ ⊆ M, s.IsPeriodicOrbit Γ := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  obtain ⟨p, hp⟩ := hM_ne
  obtain ⟨φ, hφ, -, hφM⟩ := hM_inv.exists_isTrajectoryOn_Ici hF hM hf hp
  have hω : omegaLimitSet φ ⊆ M := omegaLimitSet_subset_of_eventually_mem hM.isClosed
    ((eventually_ge_atTop 0).mono hφM)
  exact ⟨_, hω, isPeriodicOrbit_omegaLimitSet hE hF hM hf hφ hφM fun x hx => h_eq x (hω hx)⟩

/-- **Poincaré–Bendixson criterion**, one repelling equilibrium. In the plane, let `M` be a compact
forward invariant set with exactly one equilibrium `p`, at which every eigenvalue of the Jacobian
`A` has positive real part. If `M` has a point other than `p`, it contains a periodic orbit.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), Lemma 2.1. -/
@[blueprint "thm:continuousSystem-poincareBendixson-criterion-repelling"
  (title := "Poincar\\'e--Bendixson criterion, one repelling equilibrium")
  (statement := /-- Let $M \subseteq \mathbb{R}^2$ be compact and forward invariant
    (\cref{def:continuousSystem-isForwardInvariant}) for $\dot x = f(x)$, with $f$ continuously
    differentiable near every point of $M$. Let $p$ be the only equilibrium in $M$, and let every
    eigenvalue of $A = \partial f / \partial x\,(p)$ have positive real part, that is, let $-A$ be
    Hurwitz. If $M \neq \{p\}$, then $M$ contains a periodic orbit
    (\cref{def:continuousSystem-isPeriodicOrbit}).
    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), Lemma~2.1. -/)]
theorem exists_isPeriodicOrbit_of_repelling_equilibrium
    {s : ContinuousSystem ℝ² Unit Y}
    {f : ℝ² → ℝ²}
    (hF : ∀ t x, s.F t x () = f x)
    {M : Set ℝ²}
    (hM : IsCompact M)
    (hM_inv : s.IsForwardInvariant (fun _ => ()) M)
    (hf : ∀ x ∈ M, ContDiffAt ℝ 1 f x)
    {p : ℝ²}
    (hM_ne : ∃ x ∈ M, x ≠ p)
    (hp : f p = 0)
    (h_eq : ∀ x ∈ M, x ≠ p → f x ≠ 0)
    {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hJac : fderiv ℝ f p = Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) A)
    (hA : IsHurwitz (-A)) :
    ∃ Γ ⊆ M, s.IsPeriodicOrbit Γ := by
  /- Start a trajectory `φ` in `M` at a point `q ≠ p`. Its ω-limit set is a periodic orbit by the
  Poincaré–Bendixson theorem, as soon as it does not contain `p`. If it did, `φ` would come
  arbitrarily close to `p`. Run time backward from such a moment: for the field `-f` the
  equilibrium `p` is stable, so `φ` was never far from `p`, although it started at `q`. -/
  obtain ⟨q, hq, hqp⟩ := hM_ne
  obtain ⟨φ, hφ, hφ0, hφM⟩ := hM_inv.exists_isTrajectoryOn_Ici hF hM hf hq
  have hω : omegaLimitSet φ ⊆ M := omegaLimitSet_subset_of_eventually_mem hM.isClosed
    ((eventually_ge_atTop 0).mono hφM)
  suffices hpω : p ∉ omegaLimitSet φ from
    ⟨_, hω, isPeriodicOrbit_omegaLimitSet (by simp) hF hM hf hφ hφM fun x hx =>
      h_eq x (hω hx) (ne_of_mem_of_not_mem hx hpω)⟩
  intro hpω
  -- replace `f` by a globally Lipschitz field `g` that agrees with it near `M`, so that `φ` is part
  -- of a solution `y` of `ẏ = g(y)` for all time
  obtain ⟨C, hC, hMC, hCU⟩ := exists_compact_between hM (isOpen_setOf_contDiffAt f) hf
  obtain ⟨g, L, -, hg1, hg, -, hgf⟩ := exists_lipschitzWith_eqOn_of_contDiffAt hC hCU
  obtain ⟨y, hy, hφy⟩ := hφ.exists_eqOn_forall_hasDerivAt hF hg
    (hgf.mono (hMC.trans interior_subset)) hφM
  have hgf' : g =ᶠ[𝓝 p] f :=
    hgf.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.1 (hMC (hω hpω)))
  -- backward in time the equilibrium is stable: its Jacobian is `-A`
  let s' : ContinuousSystem ℝ² Unit ℝ := ⟨fun _ z _ => -g z, fun _ _ _ => 0⟩
  have hstable : s'.UniformlyStable p :=
    (hurwitz_linearization_locally_exponentially_stable (sys := s') (f := -g) (fun _ _ => rfl) (-A)
      hg1.neg (by simp [hgf'.eq_of_nhds, hp])
      (by rw [fderiv_neg, hgf'.fderiv_eq, hJac, map_neg]) hA).uniformlyStable
  obtain ⟨δ, hδ, hstay⟩ := hstable ‖q - p‖ (norm_pos_iff.2 (sub_ne_zero.2 hqp))
  -- at some time `t` the trajectory is `δ`-close to `p`; follow it back from there
  obtain ⟨t, ht, ht0⟩ := ((mem_omegaLimitSet_iff.1 hpω _ (Metric.ball_mem_nhds p hδ)).and_eventually
    (eventually_ge_atTop 0)).exists
  have hback r : HasDerivAt (fun r => y (t - r)) (-g (y (t - r))) r := by
    simpa [Function.comp_def] using (hy (t - r)).scomp r ((hasDerivAt_id r).const_sub t)
  have hback_cont : Continuous fun r => y (t - r) :=
    continuous_iff_continuousAt.2 fun r => (hback r).continuousAt
  have htraj : s'.IsTrajectoryOn (fun _ => ()) (fun r => y (t - r)) (Icc 0 t) :=
    isTrajectoryOn_of_isIntegralCurveOn (fun r _ => (hback r).hasDerivWithinAt)
      fun a b _ _ => (hg.continuous.comp hback_cont).neg.intervalIntegrable a b
  have hstart : ‖y (t - 0) - p‖ < δ := by
    rw [sub_zero, ← hφy ht0, ← dist_eq_norm]
    exact ht
  -- after time `t` it is back at `q`, which is not closer to `p` than `q`
  have hlt : ‖y (t - t) - p‖ < ‖q - p‖ :=
    hstay 0 le_rfl t _ htraj (mem_univ _) hstart t ⟨ht0, le_rfl⟩
  rw [sub_self, ← hφy self_mem_Ici, hφ0] at hlt
  exact hlt.false

/-- **Bendixson criterion.** In the plane, let `D` be open and simply connected. If the divergence
of `f` does not change sign on `D` and does not vanish identically on any nonempty open subset of
`D`, then `ẋ = f(x)` has no periodic orbit in `D`.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), Lemma 2.2. -/
@[blueprint "thm:continuousSystem-bendixson-criterion"
  (title := "Bendixson criterion")
  (statement := /-- Let $\dim E = 2$, let $D \subseteq E$ be open and simply connected, and let $f$
    be continuously differentiable on $D$. If $\operatorname{div} f \ge 0$ on $D$
    (\cref{def:divergence}) or $\operatorname{div} f \le 0$ on $D$, and $\operatorname{div} f$
    does not
    vanish identically on any nonempty open subset of $D$, then $\dot x = f(x)$ has no periodic
    orbit (\cref{def:continuousSystem-isPeriodicOrbit}) contained in $D$.
    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), Lemma~2.2. -/)]
theorem not_isPeriodicOrbit_of_divergence
    (hE : Module.finrank ℝ E = 2)
    (hF : ∀ t x, s.F t x () = f x)
    {D : Set E}
    (hD : IsOpen D)
    (hD_sc : IsSimplyConnected D)
    (hf : ContDiffOn ℝ 1 f D)
    (h_sign : (∀ x ∈ D, 0 ≤ divergence f x) ∨ (∀ x ∈ D, divergence f x ≤ 0))
    (h_ne : ∀ V ⊆ D, IsOpen V → V.Nonempty → ∃ x ∈ V, divergence f x ≠ 0)
    {Γ : Set E}
    (hΓ : Γ ⊆ D) :
    ¬ s.IsPeriodicOrbit Γ := by
  /- Suppose `Γ` is a periodic orbit in `D`, and identify the plane with `ℂ`. Since `D` is simply
  connected, the inside of `Γ` also lies in `D`, so the divergence does not change sign there. The
  field is tangent to `Γ`, so it has no flux through `Γ`, and by Green's theorem the integral of
  the divergence over the inside is zero. Hence the divergence vanishes on the inside, which is a
  nonempty open subset of `D`. -/
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  rintro ⟨φ, T, hφ, rfl⟩
  have hfD x (hx : x ∈ D) : ContDiffAt ℝ 1 f x := hf.contDiffAt (hD.mem_nhds hx)
  -- the orbit, the set `D` and the field in the complex plane
  let e : E ≃L[ℝ] ℂ := .ofFinrankEq (by rw [hE, Complex.finrank_real_complex])
  have hcurve := hφ.isSimpleClosedCurve hF (fun t => hfD _ (hΓ (mem_range_self t))) e
  set Γ' := range fun t => e (φ t)
  have hD' : IsOpen (e.symm ⁻¹' D) := hD.preimage e.symm.continuous
  have hΓD : Γ' ⊆ e.symm ⁻¹' D :=
    range_subset_iff.2 fun t => by simpa using hΓ (mem_range_self t)
  have hinside : enclosedBy Γ' ⊆ e.symm ⁻¹' D :=
    hcurve.enclosedBy_subset hD' (e.symm.toHomeomorph.isSimplyConnected_preimage.2 hD_sc) hΓD
  set F : ℂ → ℂ := fun z => e (f (e.symm z))
  -- Green's theorem needs a field on the whole plane: take `g` equal to `F` near `Γ` and its inside
  obtain ⟨C, hC, hΓC, hCD⟩ := exists_compact_between hcurve.isCompact_range_union_enclosedBy hD'
    (union_subset hΓD hinside)
  obtain ⟨g, -, -, hg, -, -, hgF⟩ := exists_lipschitzWith_eqOn_of_contDiffAt hC
    (f := F) fun z hz => e.contDiff.contDiffAt.comp z
      ((hfD _ (hCD hz)).comp z e.symm.contDiff.contDiffAt)
  have hgφ t : g (e (φ t)) = e (f (φ t)) := by
    simpa [F] using hgF (interior_subset (hΓC (.inl (mem_range_self t))))
  -- the divergence does not depend on the coordinates
  have hdiv q (hq : q ∈ enclosedBy Γ') : complexDivergence g q = divergence f (e.symm q) := by
    have hgF' : g =ᶠ[𝓝 q] F := hgF.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.1 (hΓC (.inr hq)))
    have hF' : HasFDerivAt F ((e : E →L[ℝ] ℂ).comp
        ((fderiv ℝ f (e.symm q)).comp (e.symm : ℂ →L[ℝ] E))) q :=
      e.hasFDerivAt.comp q ((((hfD _ (hinside hq)).differentiableAt
        one_ne_zero).hasFDerivAt).comp q e.symm.hasFDerivAt)
    rw [complexDivergence_eq_divergence, divergence, hgF'.fderiv_eq, hF'.fderiv]
    exact LinearMap.trace_conj' _ e.toLinearEquiv
  -- the divergence vanishes inside the orbit, against the hypothesis
  have hzero := hcurve.complexDivergence_eq_zero hg hgφ <| h_sign.imp
    (fun h q hq => hdiv q hq ▸ h _ (hinside hq)) (fun h q hq => hdiv q hq ▸ h _ (hinside hq))
  obtain ⟨x, hx, hx0⟩ := h_ne (e ⁻¹' enclosedBy Γ') (fun x hx => by simpa using hinside hx)
    (hcurve.isOpen_enclosedBy.preimage e.continuous)
    (hcurve.nonempty_enclosedBy.preimage e.surjective)
  exact hx0 (by simpa [hdiv _ hx] using hzero _ hx)

end ContinuousSystem

/-! ## The index of a planar vector field -/

/-- An equilibrium whose Jacobian has positive determinant has index `+1`. This covers every node,
focus and center.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), Lemma 2.3 (a). -/
@[blueprint "lem:equilibriumIndex-of-det-pos"
  (title := "Index of a node, a focus or a center")
  (statement := /-- Let $f(p) = 0$ and let $f$ be continuously differentiable near $p$. If
    $\det \partial f / \partial x\,(p) > 0$, then the index (\cref{def:equilibriumIndex}) of $f$
    at $p$ is $1$. The determinant is positive at every node,
    focus and center.
    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), Lemma~2.3~(a). -/)]
theorem equilibriumIndex_of_det_pos
    {f : ℝ² → ℝ²}
    {p : ℝ²}
    (hf : ContDiffAt ℝ 1 f p)
    (hp : f p = 0)
    (hdet : 0 < (fderiv ℝ f p).det) :
    equilibriumIndex f p = 1 := by
  have hd := hf.differentiableAt one_ne_zero
  refine equilibriumIndex_eq hf (eventually_ne_zero_of_det_ne_zero hd hdet.ne') ?_
  filter_upwards [eventually_circleIndexIntegral_of_det_pos (contDiffAt_complexField hf)
    (by rw [complexField_apply, hp, map_zero]) (by rwa [det_fderiv_complexField hd])] with r hr
  simpa [hr] using inv_mul_cancel₀ Real.two_pi_pos.ne'

/-- An equilibrium whose Jacobian has negative determinant, that is, a saddle, has index `-1`.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), Lemma 2.3 (b). -/
@[blueprint "lem:equilibriumIndex-of-det-neg"
  (title := "Index of a saddle")
  (statement := /-- Let $f(p) = 0$ and let $f$ be continuously differentiable near $p$. If
    $\det \partial f / \partial x\,(p) < 0$, that is, if $p$ is a saddle, then the index
    (\cref{def:equilibriumIndex}) of $f$ at $p$ is $-1$.
    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), Lemma~2.3~(b). -/)]
theorem equilibriumIndex_of_det_neg
    {f : ℝ² → ℝ²}
    {p : ℝ²}
    (hf : ContDiffAt ℝ 1 f p)
    (hp : f p = 0)
    (hdet : (fderiv ℝ f p).det < 0) :
    equilibriumIndex f p = -1 := by
  have hd := hf.differentiableAt one_ne_zero
  refine equilibriumIndex_eq hf (eventually_ne_zero_of_det_ne_zero hd hdet.ne) ?_
  filter_upwards [eventually_circleIndexIntegral_of_det_neg (contDiffAt_complexField hf)
    (by rw [complexField_apply, hp, map_zero]) (by rwa [det_fderiv_complexField hd])] with r hr
  simpa [hr] using inv_mul_cancel₀ Real.two_pi_pos.ne'

/-- A point that is not an equilibrium has index `0`. -/
private lemma equilibriumIndex_of_ne_zero {f : ℝ² → ℝ²} {p : ℝ²} (hf : ContDiffAt ℝ 1 f p)
    (hp : f p ≠ 0) : equilibriumIndex f p = 0 := by
  refine equilibriumIndex_eq hf
    (eventually_nhdsWithin_of_eventually_nhds (hf.continuousAt.eventually_ne hp)) ?_
  filter_upwards [eventually_circleIndexIntegral_of_ne_zero (contDiffAt_complexField hf)
    (by simpa [complexField_apply] using hp)] with r hr
  simp [hr]

/-- If a disc around `p` contains no equilibrium except possibly `p`, the index at `p` is the index
along the boundary circle of the disc. -/
private lemma equilibriumIndex_eq_circleIndexIntegral {f : ℝ² → ℝ²} (hf : ContDiff ℝ 1 f) {p : ℝ²}
    {r : ℝ} (hr : 0 < r)
    (hne : ∀ q ∈ Metric.closedBall (toComplex p) r, q ≠ toComplex p → complexField f q ≠ 0) :
    equilibriumIndex f p =
      (2 * Real.pi)⁻¹ * (circleIndexIntegral (complexField f) (toComplex p) r).im := by
  refine equilibriumIndex_eq hf.contDiffAt ?_ ?_
  · rw [eventually_nhdsWithin_iff]
    filter_upwards [Metric.closedBall_mem_nhds p hr] with z hz hzp
    have := hne (toComplex z) (by rwa [Metric.mem_closedBall, toComplex.dist_map])
      (toComplex.injective.ne hzp)
    simpa [complexField_apply] using this
  · -- smaller circles give the same index
    filter_upwards [Ioo_mem_nhdsGT hr] with r' hr'
    rw [im_circleIndexIntegral_eq (contDiff_complexField hf) hr'.1 hr'.2 hne]

/-- The index along a closed curve is the sum of the indices of the equilibria it winds around,
each counted with its winding number. If it winds around none (`Z = ∅`), the index is `0`.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), Lemma 2.3 (d) and (e). -/
@[blueprint "lem:fieldIndex-eq-sum"
  (title := "Index of a closed curve")
  (statement := /-- Let $f : \mathbb{R}^2 \to \mathbb{R}^2$ be continuously differentiable, and let
    $\gamma : [a, b] \to \mathbb{R}^2$ be a continuously differentiable closed curve on which $f$
    does not vanish. Let the finite set $Z$ contain every equilibrium $p$ of $f$ with
    $w(\gamma, p) \neq 0$ (\cref{def:windingNumber}). Then
    \[
      \operatorname{ind}(f, \gamma) = \sum_{p \in Z} w(\gamma, p)\, \operatorname{ind}(f, p)
    \]
    (\cref{def:fieldIndex}, \cref{def:equilibriumIndex}). In particular, the index is $0$ when
    $\gamma$
    winds around no equilibrium.
    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), Lemma~2.3~(d) and~(e). -/)]
theorem fieldIndex_eq_sum
    {f : ℝ² → ℝ²}
    (hf : ContDiff ℝ 1 f)
    {γ : ℝ → ℝ²}
    {a b : ℝ}
    (hab : a ≤ b)
    (hγ : ContDiffOn ℝ 1 γ (Icc a b))
    (hγ_closed : γ a = γ b)
    (hγ_ne : ∀ t ∈ Icc a b, f (γ t) ≠ 0)
    (Z : Finset ℝ²)
    (hZ : ∀ p, f p = 0 → windingNumber γ a b p ≠ 0 → p ∈ Z) :
    fieldIndex f γ a b = ∑ p ∈ Z, windingNumber γ a b p * equilibriumIndex f p := by
  /- Identify the plane with `ℂ`, and let `W q` be the winding integral of `γ` around `q`: its
  imaginary part is `2π` times the winding number. Around each equilibrium with nonzero winding
  number draw a disc of radius `r`, so small that the discs are disjoint, miss `γ` and contain no
  other equilibrium. Then the turning of `f` along `γ` is the sum over the discs of the winding
  number around the centre times the turning of `f` along the boundary circle, and the latter is
  the index of the equilibrium at the centre. -/
  classical
  obtain rfl | hlt := hab.eq_or_lt
  · simp [fieldIndex, windingNumber]
  -- the curve, its winding integral and the field in the complex plane
  obtain ⟨γ', hC⟩ : ∃ γ', IsC1Curve (fun t => toComplex (γ t)) γ' a b := by
    refine ⟨fun t => toComplex (derivWithin γ (Icc a b) t), hab,
      toComplex.continuous.comp_continuousOn hγ.continuousOn, fun t ht => ?_,
      toComplex.continuous.comp_continuousOn
        (hγ.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl)⟩
    have hd : HasDerivAt γ (derivWithin γ (Icc a b) t) t :=
      (hγ.differentiableOn one_ne_zero t
        (Ioo_subset_Icc_self ht)).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    exact toComplex.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt t hd
  have hC_closed : toComplex (γ a) = toComplex (γ b) := by rw [hγ_closed]
  set W := windingIntegral (fun t => toComplex (γ t)) γ' a b
  have hw p (hp : f p = 0) : windingNumber γ a b p = (2 * Real.pi)⁻¹ * (W (toComplex p)).im :=
    windingNumber_eq hC fun t ht he => hγ_ne t ht (he ▸ hp)
  -- only the equilibria with nonzero winding number contribute to the sum
  set Z₁ := Z.filter fun p => f p = 0 ∧ windingNumber γ a b p ≠ 0
  have hsum : ∑ p ∈ Z₁, windingNumber γ a b p * equilibriumIndex f p =
      ∑ p ∈ Z, windingNumber γ a b p * equilibriumIndex f p :=
    Finset.sum_filter_of_ne fun p _ hne => ⟨by_contra fun hfp => right_ne_zero_of_mul hne
      (equilibriumIndex_of_ne_zero hf.contDiffAt hfp), left_ne_zero_of_mul hne⟩
  -- in the complex plane they are all the zeros of the field that the curve winds around
  set Zc := Z₁.image toComplex
  have hZc q : q ∈ Zc ↔ complexField f q = 0 ∧ (W q).im ≠ 0 := by
    obtain ⟨p, rfl⟩ := toComplex.surjective q
    rw [toComplex.injective.mem_finset_image, Finset.mem_filter, complexField_apply,
      map_eq_zero_iff _ toComplex.injective]
    have hiff (h0 : f p = 0) : windingNumber γ a b p ≠ 0 ↔ (W (toComplex p)).im ≠ 0 := by
      simp [hw p h0, Real.pi_ne_zero]
    exact ⟨fun ⟨_, h0, hwp⟩ => ⟨h0, (hiff h0).1 hwp⟩,
      fun ⟨h0, hWp⟩ => ⟨hZ p h0 ((hiff h0).2 hWp), h0, (hiff h0).2 hWp⟩⟩
  -- small discs around them miss the curve and contain no other zero
  have hdisc c (hc : c ∈ Zc) : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ q ∈ Metric.closedBall c r,
      q ∉ (fun t => toComplex (γ t)) '' Icc a b ∧ (q ≠ c → complexField f q ≠ 0) := by
    obtain ⟨hc0, hWc⟩ := (hZc c).1 hc
    have hc_notMem : c ∉ (fun t => toComplex (γ t)) '' Icc a b := by
      rintro ⟨t, ht, rfl⟩
      exact hγ_ne t ht (by simpa [complexField_apply] using hc0)
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hC.isClosed_image.isOpen_compl c hc_notMem
    have hother : ((Zc.erase c : Finset ℂ) : Set ℂ)ᶜ ∈ 𝓝 c :=
      (Zc.erase c).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [nhdsWithin_le_nhds <| eventually_closedBall_subset <|
      inter_mem (Metric.ball_mem_nhds c hρ) hother] with r hr q hq
    refine ⟨hball (hr hq).1, fun hne h0 => (hr hq).2 ?_⟩
    -- a zero `q` in the disc has the same winding integral as `c`, so it belongs to `Zc`
    have hWq : W c = W q :=
      hC.windingIntegral_eq_of_ball hC_closed (disjoint_left.2 hball) (hr hq).1
    exact Finset.mem_erase.2 ⟨hne, (hZc q).2 ⟨h0, hWq ▸ hWc⟩⟩
  -- small discs around different points are disjoint
  have hdisjoint : ∀ᶠ r : ℝ in 𝓝[>] 0,
      (Zc : Set ℂ).PairwiseDisjoint fun c => Metric.closedBall c r := by
    simp only [Set.PairwiseDisjoint, Set.Pairwise, Finset.mem_coe, eventually_all_finset,
      eventually_imp_distrib_left]
    intro c _ c' _ hne
    filter_upwards [Ioo_mem_nhdsGT (half_pos (dist_pos.2 hne))] with r hr
    exact Metric.closedBall_disjoint_closedBall (by linarith [hr.2])
  obtain ⟨r, ⟨hdisc, hdisjoint⟩, hr⟩ := (((Finset.eventually_all Zc).2 hdisc).and hdisjoint).and
    self_mem_nhdsWithin |>.exists
  -- the turning along the curve is the sum of the turnings along the circles of radius `r`
  have hturning := hC.im_windingIntegral_comp_eq_sum hC_closed (contDiff_complexField hf)
    (fun t ht => by simpa [complexField_apply] using hγ_ne t ht) hr
    (fun c hc => disjoint_left.2 fun q hq => (hdisc c hc q hq).1) hdisjoint
    (fun c hc => ((hZc c).1 hc).2) fun q _ h0 hWq => (hZc q).2 ⟨h0, hWq⟩
  calc fieldIndex f γ a b
      = (2 * Real.pi)⁻¹ * ∑ c ∈ Zc, (2 * Real.pi)⁻¹ * (W c).im *
          (circleIndexIntegral (complexField f) c r).im := by
        rw [fieldIndex_eq hC (fun t _ => hf.contDiffAt) hγ_ne, hturning]
        rfl
    _ = ∑ p ∈ Z₁, windingNumber γ a b p * equilibriumIndex f p := by
        rw [Finset.sum_image toComplex.injective.injOn, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [hw p (Finset.mem_filter.1 hp).2.1, equilibriumIndex_eq_circleIndexIntegral hf hr
          fun q hq => (hdisc _ (Finset.mem_image_of_mem _ hp) q hq).2]
        ring
    _ = ∑ p ∈ Z, windingNumber γ a b p * equilibriumIndex f p := hsum

namespace ContinuousSystem

variable {Y : Type*} {s : ContinuousSystem ℝ² Unit Y} {f : ℝ² → ℝ²}

/-- A periodic trajectory winds exactly once around every point it encloses, in one direction or
the other. -/
@[blueprint "lem:continuousSystem-abs-windingNumber-eq-one"
  (title := "A periodic orbit winds once around the points inside it")
  (statement := /-- Let $f$ be continuously differentiable and let $\varphi$ be a periodic
    trajectory of $\dot x = f(x)$ with minimal period $T$
    (\cref{def:continuousSystem-isPeriodicTrajectory}). Then $|w(\varphi|_{[0, T]}, p)| = 1$
    (\cref{def:windingNumber}) for every point $p$ enclosed by $\varphi(\mathbb{R})$
    (\cref{def:enclosedBy}). -/)]
theorem abs_windingNumber_eq_one
    (hF : ∀ t x, s.F t x () = f x)
    (hf : ContDiff ℝ 1 f)
    {φ : ℝ → ℝ²}
    {T : ℝ}
    (hφ : s.IsPeriodicTrajectory φ T)
    {p : ℝ²}
    (hp : p ∈ enclosedBy (range φ)) :
    |windingNumber φ 0 T p| = 1 := by
  obtain ⟨σ, hσ, hw, -⟩ := hφ.exists_orientation hF hf
  rw [hw p hp.1, indicator_of_mem hp]
  rcases hσ with rfl | rfl <;> simp

/-- The index of a periodic orbit is its winding number around any point it encloses: `+1` when it
is traversed counterclockwise.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), Lemma 2.3 (c). -/
@[blueprint "lem:continuousSystem-fieldIndex-periodic"
  (title := "Index of a periodic orbit")
  (statement := /-- Let $f$ be continuously differentiable and let $\varphi$ be a periodic
    trajectory of $\dot x = f(x)$ with minimal period $T$
    (\cref{def:continuousSystem-isPeriodicTrajectory}). For every point $p$ enclosed by
    $\varphi(\mathbb{R})$ (\cref{def:enclosedBy}),
    \[
      \operatorname{ind}(f, \varphi|_{[0, T]}) = w(\varphi|_{[0, T]}, p)
    \]
    (\cref{def:fieldIndex}, \cref{def:windingNumber}). With
    \cref{lem:continuousSystem-abs-windingNumber-eq-one}, the index is $1$ when $\varphi$ is
    traversed counterclockwise.
    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), Lemma~2.3~(c). -/)]
theorem fieldIndex_eq_windingNumber
    (hF : ∀ t x, s.F t x () = f x)
    (hf : ContDiff ℝ 1 f)
    {φ : ℝ → ℝ²}
    {T : ℝ}
    (hφ : s.IsPeriodicTrajectory φ T)
    {p : ℝ²}
    (hp : p ∈ enclosedBy (range φ)) :
    fieldIndex f φ 0 T = windingNumber φ 0 T p := by
  obtain ⟨σ, -, hw, hturn⟩ := hφ.exists_orientation hF hf
  rw [hw p hp.1, indicator_of_mem hp, hturn]

/-- The indices of the equilibria inside a periodic orbit add up to one. -/
private lemma IsPeriodicTrajectory.sum_equilibriumIndex_eq_one
    (hF : ∀ t x, s.F t x () = f x) (hf : ContDiff ℝ 1 f) {φ : ℝ → ℝ²} {T : ℝ}
    (hφ : s.IsPeriodicTrajectory φ T) (Z : Finset ℝ²)
    (hZ : ∀ p, p ∈ Z ↔ p ∈ enclosedBy (range φ) ∧ f p = 0) :
    ∑ p ∈ Z, equilibriumIndex f p = 1 := by
  /- Let `σ = ± 1` be the direction of the orbit. The orbit winds `σ` times around each point of `Z`
  and not at all around the other equilibria, so its index is `σ` times the sum of the indices. But
  the index of the orbit is also `σ`. -/
  obtain ⟨σ, hσ, hw, hindex⟩ := hφ.exists_orientation hF hf
  have hd := hφ.hasDerivAt hF fun t => hf.continuous.continuousAt
  have hne := hφ.apply_ne_zero hF fun t => hf.contDiffAt
  have hφ1 : ContDiff ℝ 1 φ := by
    refine contDiff_one_iff_deriv.2 ⟨fun t => (hd t).differentiableAt, ?_⟩
    rw [funext fun t => (hd t).deriv]
    exact hf.continuous.comp hφ.continuous
  have hsum := fieldIndex_eq_sum hf hφ.period_pos.le hφ1.contDiffOn
    (by simpa using (hφ.periodic 0).symm) (fun t _ => hne t) Z fun p hp hwp => by
      refine (hZ p).2 ⟨by_contra fun hpe => hwp ?_, hp⟩
      rw [hw p (by rintro ⟨t, rfl⟩; exact hne t hp), indicator_of_notMem hpe]
  have hwZ p (hp : p ∈ Z) : windingNumber φ 0 T p = σ := by
    have hpe := ((hZ p).1 hp).1
    rw [hw p hpe.1, indicator_of_mem hpe]
  refine mul_left_cancel₀ (show σ ≠ 0 by rcases hσ with rfl | rfl <;> norm_num) ?_
  calc σ * ∑ p ∈ Z, equilibriumIndex f p
      = ∑ p ∈ Z, windingNumber φ 0 T p * equilibriumIndex f p := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun p hp => by rw [hwZ p hp]
    _ = fieldIndex f φ 0 T := hsum.symm
    _ = σ * 1 := by rw [hindex, mul_one]

/-- Every periodic orbit in the plane encloses an equilibrium.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), Corollary 2.1. -/
@[blueprint "cor:continuousSystem-exists-equilibrium-enclosedBy"
  (title := "A periodic orbit encloses an equilibrium")
  (statement := /-- Let $f : \mathbb{R}^2 \to \mathbb{R}^2$ be continuously differentiable. Every
    periodic orbit $\Gamma$ of $\dot x = f(x)$ (\cref{def:continuousSystem-isPeriodicOrbit})
    encloses (\cref{def:enclosedBy}) a point $p$ with $f(p) = 0$.
    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), Corollary~2.1. -/)]
theorem exists_equilibrium_enclosedBy
    (hF : ∀ t x, s.F t x () = f x)
    (hf : ContDiff ℝ 1 f)
    {Γ : Set ℝ²}
    (hΓ : s.IsPeriodicOrbit Γ) :
    ∃ p ∈ enclosedBy Γ, f p = 0 := by
  -- otherwise the indices of the enclosed equilibria add up to `0`, not to `1`
  obtain ⟨φ, T, hφ, rfl⟩ := hΓ
  by_contra! hne
  simpa using hφ.sum_equilibriumIndex_eq_one hF hf ∅ fun p => by simpa using hne p

/-- If the Jacobian is invertible at every equilibrium enclosed by a periodic orbit, the enclosed
equilibria with positive determinant (nodes, foci, centers) are one more than the enclosed saddles.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), Corollary 2.1. -/
@[blueprint "cor:continuousSystem-ncard-equilibria-enclosedBy"
  (title := "Counting the equilibria inside a periodic orbit")
  (statement := /-- Let $f : \mathbb{R}^2 \to \mathbb{R}^2$ be continuously differentiable and let
    $\Gamma$ be a periodic orbit of $\dot x = f(x)$
    (\cref{def:continuousSystem-isPeriodicOrbit}). Suppose $\det \partial f / \partial x\,(p) \neq
    0$ at every equilibrium $p$ enclosed by $\Gamma$ (\cref{def:enclosedBy}). Let $N$ be the number
    of these with positive determinant and $S$ the number with negative determinant. Then
    $N - S = 1$.
    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), Corollary~2.1. -/)]
theorem ncard_equilibria_enclosedBy
    (hF : ∀ t x, s.F t x () = f x)
    (hf : ContDiff ℝ 1 f)
    {Γ : Set ℝ²}
    (hΓ : s.IsPeriodicOrbit Γ)
    (hdet : ∀ p ∈ enclosedBy Γ, f p = 0 → (fderiv ℝ f p).det ≠ 0) :
    {p ∈ enclosedBy Γ ∩ f ⁻¹' {0} | 0 < (fderiv ℝ f p).det}.ncard =
      {p ∈ enclosedBy Γ ∩ f ⁻¹' {0} | (fderiv ℝ f p).det < 0}.ncard + 1 := by
  /- The indices of the enclosed equilibria add up to `1`. Each index is the sign of the
  determinant, so the sum is the number of equilibria with positive determinant minus the number of
  those with negative determinant. -/
  classical
  obtain ⟨φ, T, hφ, rfl⟩ := hΓ
  -- there are finitely many: otherwise they accumulate at an equilibrium `p` in the compact set
  -- formed by the orbit and its inside, but an equilibrium with invertible Jacobian is isolated
  have hfin : (enclosedBy (range φ) ∩ f ⁻¹' {0}).Finite := by
    by_contra hinf
    obtain ⟨p, hp, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf
      ((hφ.isCompact_range_union_enclosedBy hF hf).inter_right
        (isClosed_singleton.preimage hf.continuous)) (inter_subset_inter_left _ subset_union_right)
    have hpe : p ∈ enclosedBy (range φ) := hp.1.resolve_left (by
      rintro ⟨t, rfl⟩
      exact hφ.apply_ne_zero hF (fun t => hf.contDiffAt) t hp.2)
    obtain ⟨z, hz, hz0⟩ := ((accPt_iff_frequently_nhdsNE.1 hacc).and_eventually
      (eventually_ne_zero_of_det_ne_zero (hf.differentiable one_ne_zero p)
        (hdet p hpe hp.2))).exists
    exact hz0 hz.2
  have hsum := hφ.sum_equilibriumIndex_eq_one hF hf hfin.toFinset fun p => by simp
  -- each index is `1` or `-1`
  have hind p (hp : p ∈ hfin.toFinset) : equilibriumIndex f p =
      (if 0 < (fderiv ℝ f p).det then 1 else 0) - if (fderiv ℝ f p).det < 0 then 1 else 0 := by
    rw [Finite.mem_toFinset] at hp
    rcases (hdet p hp.1 hp.2).lt_or_gt with h | h
    · simp [h, h.not_gt, equilibriumIndex_of_det_neg hf.contDiffAt hp.2 h]
    · simp [h, h.not_gt, equilibriumIndex_of_det_pos hf.contDiffAt hp.2 h]
  rw [Finset.sum_congr rfl hind, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole] at hsum
  have hcard (P : ℝ² → Prop) [DecidablePred P] :
      {p ∈ enclosedBy (range φ) ∩ f ⁻¹' {0} | P p}.ncard = (hfin.toFinset.filter P).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext p
    simp
  rw [hcard, hcard, ← Nat.cast_inj (R := ℝ)]
  push_cast
  linarith

end ContinuousSystem
