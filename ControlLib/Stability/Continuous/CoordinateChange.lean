/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import ControlLib.Stability.Continuous.Defs
public import ControlLib.Systems.CoordinateChange
public import Architect

/-!
# `Stability.Continuous.CoordinateChange` — stability does not depend on the coordinates

For an invertible continuous affine map `φ`, each stability notion holds for the system in the
coordinates `z = φ x` (`ContinuousSystem.changeCoordinates`) at `φ x_eq`, relative to `φ '' C`,
exactly when it
holds for the original system at `x_eq` relative to `C`.  The map `φ` distorts distances by
bounded factors, so the constants change and the notion does not.

Each notion has a forward result in dot notation, `h.changeCoordinates φ`, so that a proof defines
the coordinate change on one line and applies it on the next, and an equivalence.  Both are stated
relative to a set, and again for the whole space.

Not included: the notions that carry a fixed radius or bound as an argument
(`HasUniformConvergenceTimeOn`, `UniformlyUltimatelyBoundedOn`,
`GloballyUniformlyUltimatelyBoundedOn`); the radius or bound changes with the coordinates.
-/

@[expose] public section

open Set Filter Topology

namespace ContinuousSystem

variable {E E' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  {s : ContinuousSystem E Unit} {C : Set E} {x_eq : E}

/-! ### Distances in the two coordinate systems -/

omit [CompleteSpace E] [CompleteSpace E'] in
/-- An invertible continuous affine map is Lipschitz. -/
private lemma exists_norm_sub_le (φ : E ≃ᴬ[ℝ] E') :
    ∃ a > (0 : ℝ), ∀ x y : E, ‖φ x - φ y‖ ≤ a * ‖x - y‖ := by
  refine ⟨‖(φ : E →ᴬ[ℝ] E').contLinear‖ + 1, by positivity, fun x y => ?_⟩
  have h := (φ : E →ᴬ[ℝ] E').contLinear_apply_vsub x y
  simp only [vsub_eq_sub, ContinuousAffineEquiv.coe_toContinuousAffineMap] at h
  rw [← h]
  exact ((φ : E →ᴬ[ℝ] E').contLinear.le_opNorm _).trans (by gcongr; linarith)

omit [CompleteSpace E] [CompleteSpace E'] in
/-- The distance to `φ x_eq` and the distance of the preimage to `x_eq` bound each other. -/
private lemma exists_norm_bounds (φ : E ≃ᴬ[ℝ] E') (x_eq : E) :
    ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), (∀ z : E', ‖z - φ x_eq‖ ≤ a * ‖φ.symm z - x_eq‖) ∧
      ∀ z : E', ‖φ.symm z - x_eq‖ ≤ b * ‖z - φ x_eq‖ := by
  obtain ⟨a, ha, hφ⟩ := exists_norm_sub_le φ
  obtain ⟨b, hb, hφ'⟩ := exists_norm_sub_le φ.symm
  refine ⟨a, ha, b, hb, fun z => ?_, fun z => ?_⟩
  · simpa only [φ.apply_symm_apply] using hφ (φ.symm z) x_eq
  · simpa only [φ.symm_apply_apply] using hφ' z (φ x_eq)

omit [CompleteSpace E] [CompleteSpace E'] in
/-- The preimage of a point of `φ '' C` lies in `C`. -/
private lemma symm_mem_of_mem_image {φ : E ≃ᴬ[ℝ] E'} {z : E'} (h : z ∈ φ '' C) :
    φ.symm z ∈ C := by
  obtain ⟨c, hc, rfl⟩ := h
  rwa [φ.symm_apply_apply]

omit [CompleteSpace E] [CompleteSpace E'] in
/-- `φ` carries convergence of the preimages to convergence. -/
private lemma tendsto_of_tendsto_symm {φ : E ≃ᴬ[ℝ] E'} {z : ℝ → E'}
    (h : Tendsto (fun t => φ.symm (z t)) atTop (𝓝 x_eq)) : Tendsto z atTop (𝓝 (φ x_eq)) := by
  exact ((φ.continuous.tendsto x_eq).comp h).congr fun t => φ.apply_symm_apply (z t)


/-! ### Stability -/

/-- Stability carries over to new coordinates, relative to a set. -/
@[blueprint "lem:continuousSystem-stableOn-changeCoordinates"
  (title := "Stability carries over to new coordinates, relative to a set")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between
    Banach spaces and $s$ a system with no controls on $E$. If $x_{\mathrm{eq}}$ is stable
    relative to a set $C \subseteq E$ (\cref{def:continuousSystem-stableOn}) for $s$, then
    $\varphi(x_{\mathrm{eq}})$ is stable relative to $\varphi(C)$ for the system in the
    coordinates $z = \varphi(x)$ (\cref{def:continuousSystem-changeCoordinates}). -/)
  (proof := /-- Trajectories of the two systems correspond
    (\cref{lem:continuousSystem-isTrajectoryOn-changeCoordinates-iff}), and $\varphi$ and
    $\varphi^{-1}$ are Lipschitz, so the distance to $\varphi(x_{\mathrm{eq}})$ and the distance
    of the preimage to $x_{\mathrm{eq}}$ bound each other up to constant factors; the constants
    of the definition are rescaled. -/)]
theorem StableOn.changeCoordinates (h : s.StableOn C x_eq) (φ : E ≃ᴬ[ℝ] E') :
    (s.changeCoordinates φ).StableOn (φ '' C) (φ x_eq) := by
  obtain ⟨a, ha, b, hb, hab, hba⟩ := exists_norm_bounds φ x_eq
  intro ε hε t₀ ht₀
  obtain ⟨δ, hδ, hs⟩ := h (ε / a) (div_pos hε ha) t₀ ht₀
  refine ⟨δ / b, div_pos hδ hb, fun t₁ z hz hz₀ hzδ t ht => ?_⟩
  have hx := hs t₁ _ (isTrajectoryOn_changeCoordinates_iff.mp hz) (symm_mem_of_mem_image hz₀)
    ((hba _).trans_lt ((lt_div_iff₀' hb).mp hzδ)) t ht
  exact (hab _).trans_lt ((lt_div_iff₀' ha).mp hx)

/-- Stability relative to a set does not depend on the coordinates. -/
@[blueprint "lem:continuousSystem-stableOn-changeCoordinates-iff"
  (title := "Stability in new coordinates, relative to a set")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between Banach
    spaces and
    $s$ a system with no controls on $E$. For a set $C \subseteq E$, $\varphi(x_{\mathrm{eq}})$
    is stable relative to $\varphi(C)$ (\cref{def:continuousSystem-stableOn}) for the system in
    the coordinates $z = \varphi(x)$ (\cref{def:continuousSystem-changeCoordinates}) if and only if
    $x_{\mathrm{eq}}$ is stable relative to $C$ for $s$. -/)
  (proof := /-- Both directions are \cref{lem:continuousSystem-stableOn-changeCoordinates},
    for $\varphi$ and for $\varphi^{-1}$, with
    \cref{lem:continuousSystem-changeCoordinates-changeCoordinates-symm}. -/)]
theorem stableOn_changeCoordinates_iff {φ : E ≃ᴬ[ℝ] E'} :
    (s.changeCoordinates φ).StableOn (φ '' C) (φ x_eq) ↔ s.StableOn C x_eq := by
  refine ⟨fun h => ?_, fun h => h.changeCoordinates φ⟩
  have := h.changeCoordinates φ.symm
  rwa [changeCoordinates_changeCoordinates_symm, φ.symm_image_image, φ.symm_apply_apply] at this

/-- Stability does not depend on the coordinates. -/
@[blueprint "lem:continuousSystem-stable-changeCoordinates-iff"
  (title := "Stability in new coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between Banach
    spaces and
    $s$ a system with no controls on $E$. Then $\varphi(x_{\mathrm{eq}})$ is stable
    (\cref{def:continuousSystem-stable}) for the system in the coordinates $z = \varphi(x)$
    (\cref{def:continuousSystem-changeCoordinates}) if and only if $x_{\mathrm{eq}}$ is stable for
    $s$. -/)
  (proof := /-- The case $C = E$ of \cref{lem:continuousSystem-stableOn-changeCoordinates-iff},
    since $\varphi(E)
    = E'$. -/)]
theorem stable_changeCoordinates_iff {φ : E ≃ᴬ[ℝ] E'} :
    (s.changeCoordinates φ).Stable (φ x_eq) ↔ s.Stable x_eq := by
  have h := stableOn_changeCoordinates_iff (s := s) (φ := φ) (C := univ) (x_eq := x_eq)
  rwa [image_univ_of_surjective φ.surjective] at h

/-- Stability carries over to new coordinates. -/
@[blueprint "lem:continuousSystem-stable-changeCoordinates"
  (title := "Stability carries over to new coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between
    Banach spaces and $s$ a system with no controls on $E$. If $x_{\mathrm{eq}}$ is stable
    (\cref{def:continuousSystem-stable}) for $s$, then $\varphi(x_{\mathrm{eq}})$ is stable for
    the system in the coordinates $z = \varphi(x)$
    (\cref{def:continuousSystem-changeCoordinates}). -/)
  (proof := /-- One direction of \cref{lem:continuousSystem-stable-changeCoordinates-iff}. -/)]
theorem Stable.changeCoordinates (h : s.Stable x_eq) (φ : E ≃ᴬ[ℝ] E') :
    (s.changeCoordinates φ).Stable (φ x_eq) :=
  stable_changeCoordinates_iff.mpr h

/-- Instability relative to a set does not depend on the coordinates. -/
@[blueprint "lem:continuousSystem-unstableOn-changeCoordinates-iff"
  (title := "Instability in new coordinates, relative to a set")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between Banach
    spaces and
    $s$ a system with no controls on $E$. For a set $C \subseteq E$, $\varphi(x_{\mathrm{eq}})$
    is unstable relative to $\varphi(C)$ (\cref{def:continuousSystem-unstableOn}) for the system
    in the coordinates $z = \varphi(x)$ (\cref{def:continuousSystem-changeCoordinates}) if and only
    if
    $x_{\mathrm{eq}}$ is unstable relative to $C$ for $s$. -/)
  (proof := /-- Instability is the negation of stability, so this is
    \cref{lem:continuousSystem-stableOn-changeCoordinates-iff}. -/)]
theorem unstableOn_changeCoordinates_iff {φ : E ≃ᴬ[ℝ] E'} :
    (s.changeCoordinates φ).UnstableOn (φ '' C) (φ x_eq) ↔ s.UnstableOn C x_eq :=
  not_congr stableOn_changeCoordinates_iff

/-- Instability carries over to new coordinates, relative to a set. -/
@[blueprint "lem:continuousSystem-unstableOn-changeCoordinates"
  (title := "Instability carries over to new coordinates, relative to a set")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between
    Banach spaces and $s$ a system with no controls on $E$. If $x_{\mathrm{eq}}$ is unstable
    relative to a set $C \subseteq E$ (\cref{def:continuousSystem-unstableOn}) for $s$, then
    $\varphi(x_{\mathrm{eq}})$ is unstable relative to $\varphi(C)$ for the system in the
    coordinates $z = \varphi(x)$ (\cref{def:continuousSystem-changeCoordinates}). -/)
  (proof := /-- One direction of
    \cref{lem:continuousSystem-unstableOn-changeCoordinates-iff}. -/)]
theorem UnstableOn.changeCoordinates (h : s.UnstableOn C x_eq) (φ : E ≃ᴬ[ℝ] E') :
    (s.changeCoordinates φ).UnstableOn (φ '' C) (φ x_eq) :=
  unstableOn_changeCoordinates_iff.mpr h

/-- Instability does not depend on the coordinates. -/
@[blueprint "lem:continuousSystem-unstable-changeCoordinates-iff"
  (title := "Instability in new coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between Banach
    spaces and
    $s$ a system with no controls on $E$. Then $\varphi(x_{\mathrm{eq}})$ is unstable
    (\cref{def:continuousSystem-unstable}) for the system in the coordinates $z = \varphi(x)$
    (\cref{def:continuousSystem-changeCoordinates}) if and only if $x_{\mathrm{eq}}$ is unstable
    for $s$. -/)
  (proof := /-- Instability is the negation of stability, so this is
    \cref{lem:continuousSystem-stable-changeCoordinates-iff}. -/)]
theorem unstable_changeCoordinates_iff {φ : E ≃ᴬ[ℝ] E'} :
    (s.changeCoordinates φ).Unstable (φ x_eq) ↔ s.Unstable x_eq :=
  not_congr stable_changeCoordinates_iff

/-- Instability carries over to new coordinates. -/
@[blueprint "lem:continuousSystem-unstable-changeCoordinates"
  (title := "Instability carries over to new coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between
    Banach spaces and $s$ a system with no controls on $E$. If $x_{\mathrm{eq}}$ is unstable
    (\cref{def:continuousSystem-unstable}) for $s$, then $\varphi(x_{\mathrm{eq}})$ is unstable
    for the system in the coordinates $z = \varphi(x)$
    (\cref{def:continuousSystem-changeCoordinates}). -/)
  (proof := /-- One direction of \cref{lem:continuousSystem-unstable-changeCoordinates-iff}. -/)]
theorem Unstable.changeCoordinates (h : s.Unstable x_eq) (φ : E ≃ᴬ[ℝ] E') :
    (s.changeCoordinates φ).Unstable (φ x_eq) :=
  unstable_changeCoordinates_iff.mpr h

/-- Uniform stability carries over to new coordinates, relative to a set. -/
@[blueprint "lem:continuousSystem-uniformlyStableOn-changeCoordinates"
  (title := "Uniform stability carries over to new coordinates, relative to a set")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between
    Banach spaces and $s$ a system with no controls on $E$. If $x_{\mathrm{eq}}$ is uniformly
    stable relative to a set $C \subseteq E$ (\cref{def:continuousSystem-uniformlyStableOn}) for
    $s$, then $\varphi(x_{\mathrm{eq}})$ is uniformly stable relative to $\varphi(C)$ for the
    system in the coordinates $z = \varphi(x)$ (\cref{def:continuousSystem-changeCoordinates}). -/)
  (proof := /-- Trajectories of the two systems correspond
    (\cref{lem:continuousSystem-isTrajectoryOn-changeCoordinates-iff}), and $\varphi$ and
    $\varphi^{-1}$ are Lipschitz, so the distance to $\varphi(x_{\mathrm{eq}})$ and the distance
    of the preimage to $x_{\mathrm{eq}}$ bound each other up to constant factors; the constants
    of the definition are rescaled. -/)]
theorem UniformlyStableOn.changeCoordinates (h : s.UniformlyStableOn C x_eq) (φ : E ≃ᴬ[ℝ] E') :
    (s.changeCoordinates φ).UniformlyStableOn (φ '' C) (φ x_eq) := by
  obtain ⟨a, ha, b, hb, hab, hba⟩ := exists_norm_bounds φ x_eq
  intro ε hε
  obtain ⟨δ, hδ, hs⟩ := h (ε / a) (div_pos hε ha)
  refine ⟨δ / b, div_pos hδ hb, fun t₀ ht₀ t₁ z hz hz₀ hzδ t ht => ?_⟩
  have hx := hs t₀ ht₀ t₁ _ (isTrajectoryOn_changeCoordinates_iff.mp hz) (symm_mem_of_mem_image hz₀)
    ((hba _).trans_lt ((lt_div_iff₀' hb).mp hzδ)) t ht
  exact (hab _).trans_lt ((lt_div_iff₀' ha).mp hx)

/-- Uniform stability relative to a set does not depend on the coordinates. -/
@[blueprint "lem:continuousSystem-uniformlyStableOn-changeCoordinates-iff"
  (title := "Uniform stability in new coordinates, relative to a set")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between Banach
    spaces and
    $s$ a system with no controls on $E$. For a set $C \subseteq E$, $\varphi(x_{\mathrm{eq}})$
    is uniformly stable relative to $\varphi(C)$ (\cref{def:continuousSystem-uniformlyStableOn})
    for the system in the coordinates $z = \varphi(x)$
    (\cref{def:continuousSystem-changeCoordinates}) if and
    only if $x_{\mathrm{eq}}$ is uniformly stable relative to $C$ for $s$. -/)
  (proof := /-- Both directions are
    \cref{lem:continuousSystem-uniformlyStableOn-changeCoordinates}, for $\varphi$ and for
    $\varphi^{-1}$, with \cref{lem:continuousSystem-changeCoordinates-changeCoordinates-symm}. -/)]
theorem uniformlyStableOn_changeCoordinates_iff {φ : E ≃ᴬ[ℝ] E'} :
    (s.changeCoordinates φ).UniformlyStableOn (φ '' C) (φ x_eq) ↔ s.UniformlyStableOn C x_eq := by
  refine ⟨fun h => ?_, fun h => h.changeCoordinates φ⟩
  have := h.changeCoordinates φ.symm
  rwa [changeCoordinates_changeCoordinates_symm, φ.symm_image_image, φ.symm_apply_apply] at this

/-- Uniform stability does not depend on the coordinates. -/
@[blueprint "lem:continuousSystem-uniformlyStable-changeCoordinates-iff"
  (title := "Uniform stability in new coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between Banach
    spaces and
    $s$ a system with no controls on $E$. Then $\varphi(x_{\mathrm{eq}})$ is uniformly stable
    (\cref{def:continuousSystem-uniformlyStable}) for the system in the coordinates $z =
    \varphi(x)$ (\cref{def:continuousSystem-changeCoordinates}) if and only if $x_{\mathrm{eq}}$ is
    uniformly
    stable for $s$. -/)
  (proof := /-- The case $C = E$ of
    \cref{lem:continuousSystem-uniformlyStableOn-changeCoordinates-iff}, since
    $\varphi(E)
    = E'$. -/)]
theorem uniformlyStable_changeCoordinates_iff {φ : E ≃ᴬ[ℝ] E'} :
    (s.changeCoordinates φ).UniformlyStable (φ x_eq) ↔ s.UniformlyStable x_eq := by
  have h := uniformlyStableOn_changeCoordinates_iff (s := s) (φ := φ) (C := univ) (x_eq := x_eq)
  rwa [image_univ_of_surjective φ.surjective] at h

/-- Uniform stability carries over to new coordinates. -/
@[blueprint "lem:continuousSystem-uniformlyStable-changeCoordinates"
  (title := "Uniform stability carries over to new coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between
    Banach spaces and $s$ a system with no controls on $E$. If $x_{\mathrm{eq}}$ is uniformly
    stable (\cref{def:continuousSystem-uniformlyStable}) for $s$, then
    $\varphi(x_{\mathrm{eq}})$ is uniformly stable for the system in the coordinates $z =
    \varphi(x)$ (\cref{def:continuousSystem-changeCoordinates}). -/)
  (proof := /-- One direction of
    \cref{lem:continuousSystem-uniformlyStable-changeCoordinates-iff}. -/)]
theorem UniformlyStable.changeCoordinates (h : s.UniformlyStable x_eq) (φ : E ≃ᴬ[ℝ] E') :
    (s.changeCoordinates φ).UniformlyStable (φ x_eq) :=
  uniformlyStable_changeCoordinates_iff.mpr h

/-- Global uniform stability carries over to new coordinates, relative to a set. -/
@[blueprint "lem:continuousSystem-globallyUniformlyStableOn-changeCoordinates"
  (title := "Global uniform stability carries over to new coordinates, relative to a set")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between
    Banach spaces and $s$ a system with no controls on $E$. If $x_{\mathrm{eq}}$ is globally
    uniformly stable relative to a set $C \subseteq E$
    (\cref{def:continuousSystem-globallyUniformlyStableOn}) for $s$, then
    $\varphi(x_{\mathrm{eq}})$ is globally uniformly stable relative to $\varphi(C)$ for the
    system in the coordinates $z = \varphi(x)$ (\cref{def:continuousSystem-changeCoordinates}). -/)
  (proof := /-- Trajectories of the two systems correspond
    (\cref{lem:continuousSystem-isTrajectoryOn-changeCoordinates-iff}), and $\varphi$ and
    $\varphi^{-1}$ are Lipschitz, so the distance to $\varphi(x_{\mathrm{eq}})$ and the distance
    of the preimage to $x_{\mathrm{eq}}$ bound each other up to constant factors; the constants
    of the definition are rescaled. -/)]
theorem GloballyUniformlyStableOn.changeCoordinates (h : s.GloballyUniformlyStableOn C x_eq)
    (φ : E ≃ᴬ[ℝ] E') :
    (s.changeCoordinates φ).GloballyUniformlyStableOn (φ '' C) (φ x_eq) := by
  obtain ⟨a, ha, b, hb, hab, hba⟩ := exists_norm_bounds φ x_eq
  obtain ⟨δ, hδ, hδt, hs⟩ := h
  refine ⟨fun ε => δ (ε / a) / b, fun ε hε => div_pos (hδ _ (div_pos hε ha)) hb,
    (hδt.comp (tendsto_id.atTop_div_const ha)).atTop_div_const hb,
    fun ε hε t₀ ht₀ t₁ z hz hz₀ hzδ t ht => ?_⟩
  have hx := hs (ε / a) (div_pos hε ha) t₀ ht₀ t₁ _ (isTrajectoryOn_changeCoordinates_iff.mp hz)
    (symm_mem_of_mem_image hz₀) ((hba _).trans_lt ((lt_div_iff₀' hb).mp hzδ)) t ht
  exact (hab _).trans_lt ((lt_div_iff₀' ha).mp hx)

/-- Global uniform stability relative to a set does not depend on the coordinates. -/
@[blueprint "lem:continuousSystem-globallyUniformlyStableOn-changeCoordinates-iff"
  (title := "Global uniform stability in new coordinates, relative to a set")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between Banach
    spaces and
    $s$ a system with no controls on $E$. For a set $C \subseteq E$, $\varphi(x_{\mathrm{eq}})$
    is globally uniformly stable relative to $\varphi(C)$
    (\cref{def:continuousSystem-globallyUniformlyStableOn}) for the system in the coordinates $z
    = \varphi(x)$ (\cref{def:continuousSystem-changeCoordinates}) if and only if $x_{\mathrm{eq}}$
    is globally
    uniformly stable relative to $C$ for $s$. -/)
  (proof := /-- Both directions are
    \cref{lem:continuousSystem-globallyUniformlyStableOn-changeCoordinates}, for $\varphi$ and
    for $\varphi^{-1}$, with
    \cref{lem:continuousSystem-changeCoordinates-changeCoordinates-symm}. -/)]
theorem globallyUniformlyStableOn_changeCoordinates_iff {φ : E ≃ᴬ[ℝ] E'} :
    (s.changeCoordinates φ).GloballyUniformlyStableOn (φ '' C) (φ x_eq) ↔
      s.GloballyUniformlyStableOn C x_eq := by
  refine ⟨fun h => ?_, fun h => h.changeCoordinates φ⟩
  have := h.changeCoordinates φ.symm
  rwa [changeCoordinates_changeCoordinates_symm, φ.symm_image_image, φ.symm_apply_apply] at this

/-- Global uniform stability does not depend on the coordinates. -/
@[blueprint "lem:continuousSystem-globallyUniformlyStable-changeCoordinates-iff"
  (title := "Global uniform stability in new coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between Banach
    spaces and
    $s$ a system with no controls on $E$. Then $\varphi(x_{\mathrm{eq}})$ is globally uniformly
    stable (\cref{def:continuousSystem-globallyUniformlyStable}) for the system in the
    coordinates $z = \varphi(x)$ (\cref{def:continuousSystem-changeCoordinates}) if and only if
    $x_{\mathrm{eq}}$ is globally uniformly stable for $s$. -/)
  (proof := /-- The case $C = E$ of
    \cref{lem:continuousSystem-globallyUniformlyStableOn-changeCoordinates-iff},
    since
    $\varphi(E) = E'$. -/)]
theorem globallyUniformlyStable_changeCoordinates_iff {φ : E ≃ᴬ[ℝ] E'} :
    (s.changeCoordinates φ).GloballyUniformlyStable (φ x_eq) ↔ s.GloballyUniformlyStable x_eq := by
  have h :=
    globallyUniformlyStableOn_changeCoordinates_iff (s := s) (φ := φ) (C := univ) (x_eq := x_eq)
  rwa [image_univ_of_surjective φ.surjective] at h

/-- Global uniform stability carries over to new coordinates. -/
@[blueprint "lem:continuousSystem-globallyUniformlyStable-changeCoordinates"
  (title := "Global uniform stability carries over to new coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between
    Banach spaces and $s$ a system with no controls on $E$. If $x_{\mathrm{eq}}$ is globally
    uniformly stable (\cref{def:continuousSystem-globallyUniformlyStable}) for $s$, then
    $\varphi(x_{\mathrm{eq}})$ is globally uniformly stable for the system in the coordinates $z
    = \varphi(x)$ (\cref{def:continuousSystem-changeCoordinates}). -/)
  (proof := /-- One direction of
    \cref{lem:continuousSystem-globallyUniformlyStable-changeCoordinates-iff}. -/)]
theorem GloballyUniformlyStable.changeCoordinates (h : s.GloballyUniformlyStable x_eq)
    (φ : E ≃ᴬ[ℝ] E') :
    (s.changeCoordinates φ).GloballyUniformlyStable (φ x_eq) :=
  globallyUniformlyStable_changeCoordinates_iff.mpr h

/-! ### Asymptotic stability -/

/-- Local asymptotic stability carries over to new coordinates, relative to a set. -/
@[blueprint "lem:continuousSystem-locallyAsymptoticallyStableOn-changeCoordinates"
  (title := "Local asymptotic stability carries over to new coordinates, relative to a set")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between
    Banach spaces and $s$ a system with no controls on $E$. If $x_{\mathrm{eq}}$ is locally
    asymptotically stable relative to a set $C \subseteq E$
    (\cref{def:continuousSystem-locallyAsymptoticallyStableOn}) for $s$, then
    $\varphi(x_{\mathrm{eq}})$ is locally asymptotically stable relative to $\varphi(C)$ for the
    system in the coordinates $z = \varphi(x)$ (\cref{def:continuousSystem-changeCoordinates}). -/)
  (proof := /-- Trajectories of the two systems correspond
    (\cref{lem:continuousSystem-isTrajectoryOn-changeCoordinates-iff}), and $\varphi$ and
    $\varphi^{-1}$ are Lipschitz, so the distance to $\varphi(x_{\mathrm{eq}})$ and the distance
    of the preimage to $x_{\mathrm{eq}}$ bound each other up to constant factors; the constants
    of the definition are rescaled. Forward completeness transfers by
    \cref{lem:continuousSystem-isForwardCompleteOn-changeCoordinates-iff}, and convergence
    because $\varphi$ is continuous. -/)]
theorem LocallyAsymptoticallyStableOn.changeCoordinates
    (h : s.LocallyAsymptoticallyStableOn C x_eq) (φ : E ≃ᴬ[ℝ] E') :
    (s.changeCoordinates φ).LocallyAsymptoticallyStableOn (φ '' C) (φ x_eq) := by
  obtain ⟨a, ha, b, hb, hab, hba⟩ := exists_norm_bounds φ x_eq
  refine ⟨h.1.changeCoordinates φ, fun t₀ ht₀ => ?_⟩
  obtain ⟨c, hc, hfc, hconv⟩ := h.2 t₀ ht₀
  refine ⟨c / b, div_pos hc hb, fun t₁ z ht hz hz₀ => ?_, fun z hz hz₀ hzc => ?_⟩
  · refine isForwardCompleteOn_changeCoordinates_iff.mpr hfc t₁ z ht hz
      ⟨φ.symm (z t₀), ⟨?_, symm_mem_of_mem_image hz₀.2⟩, φ.apply_symm_apply _⟩
    have hz₀' := hz₀.1
    rw [Metric.mem_ball, dist_eq_norm] at hz₀' ⊢
    exact (hba _).trans_lt ((lt_div_iff₀' hb).mp hz₀')
  · exact tendsto_of_tendsto_symm (hconv _ (isTrajectoryOn_changeCoordinates_iff.mp hz)
      (symm_mem_of_mem_image hz₀) ((hba _).trans_lt ((lt_div_iff₀' hb).mp hzc)))

/-- Local asymptotic stability relative to a set does not depend on the coordinates. -/
@[blueprint "lem:continuousSystem-locallyAsymptoticallyStableOn-changeCoordinates-iff"
  (title := "Local asymptotic stability in new coordinates, relative to a set")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between Banach
    spaces and
    $s$ a system with no controls on $E$. For a set $C \subseteq E$, $\varphi(x_{\mathrm{eq}})$
    is locally asymptotically stable relative to $\varphi(C)$
    (\cref{def:continuousSystem-locallyAsymptoticallyStableOn}) for the system in the
    coordinates $z = \varphi(x)$ (\cref{def:continuousSystem-changeCoordinates}) if and only if
    $x_{\mathrm{eq}}$ is locally asymptotically stable relative to $C$ for $s$. -/)
  (proof := /-- Both directions are
    \cref{lem:continuousSystem-locallyAsymptoticallyStableOn-changeCoordinates}, for $\varphi$
    and for $\varphi^{-1}$, with
    \cref{lem:continuousSystem-changeCoordinates-changeCoordinates-symm}. -/)]
theorem locallyAsymptoticallyStableOn_changeCoordinates_iff {φ : E ≃ᴬ[ℝ] E'} :
    (s.changeCoordinates φ).LocallyAsymptoticallyStableOn (φ '' C) (φ x_eq) ↔
      s.LocallyAsymptoticallyStableOn C x_eq := by
  refine ⟨fun h => ?_, fun h => h.changeCoordinates φ⟩
  have := h.changeCoordinates φ.symm
  rwa [changeCoordinates_changeCoordinates_symm, φ.symm_image_image, φ.symm_apply_apply] at this

/-- Local asymptotic stability does not depend on the coordinates. -/
@[blueprint "lem:continuousSystem-locallyAsymptoticallyStable-changeCoordinates-iff"
  (title := "Local asymptotic stability in new coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between Banach
    spaces and
    $s$ a system with no controls on $E$. Then $\varphi(x_{\mathrm{eq}})$ is locally
    asymptotically stable (\cref{def:continuousSystem-locallyAsymptoticallyStable}) for the
    system in the coordinates $z = \varphi(x)$ (\cref{def:continuousSystem-changeCoordinates}) if
    and only if
    $x_{\mathrm{eq}}$ is locally asymptotically stable for $s$. -/)
  (proof := /-- The case $C = E$ of
    \cref{lem:continuousSystem-locallyAsymptoticallyStableOn-changeCoordinates-iff}, since
    $\varphi(E) = E'$. -/)]
theorem locallyAsymptoticallyStable_changeCoordinates_iff {φ : E ≃ᴬ[ℝ] E'} :
    (s.changeCoordinates φ).LocallyAsymptoticallyStable (φ x_eq) ↔
      s.LocallyAsymptoticallyStable x_eq := by
  have h :=
    locallyAsymptoticallyStableOn_changeCoordinates_iff (s := s) (φ := φ) (C := univ) (x_eq := x_eq)
  rwa [image_univ_of_surjective φ.surjective] at h

/-- Local asymptotic stability carries over to new coordinates. -/
@[blueprint "lem:continuousSystem-locallyAsymptoticallyStable-changeCoordinates"
  (title := "Local asymptotic stability carries over to new coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between
    Banach spaces and $s$ a system with no controls on $E$. If $x_{\mathrm{eq}}$ is locally
    asymptotically stable (\cref{def:continuousSystem-locallyAsymptoticallyStable}) for $s$,
    then $\varphi(x_{\mathrm{eq}})$ is locally asymptotically stable for the system in the
    coordinates $z = \varphi(x)$ (\cref{def:continuousSystem-changeCoordinates}). -/)
  (proof := /-- One direction of
    \cref{lem:continuousSystem-locallyAsymptoticallyStable-changeCoordinates-iff}. -/)]
theorem LocallyAsymptoticallyStable.changeCoordinates (h : s.LocallyAsymptoticallyStable x_eq)
    (φ : E ≃ᴬ[ℝ] E') :
    (s.changeCoordinates φ).LocallyAsymptoticallyStable (φ x_eq) :=
  locallyAsymptoticallyStable_changeCoordinates_iff.mpr h

/-- Global asymptotic stability carries over to new coordinates, relative to a set. -/
@[blueprint "lem:continuousSystem-globallyAsymptoticallyStableOn-changeCoordinates"
  (title := "Global asymptotic stability carries over to new coordinates, relative to a set")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between
    Banach spaces and $s$ a system with no controls on $E$. If $x_{\mathrm{eq}}$ is globally
    asymptotically stable relative to a set $C \subseteq E$
    (\cref{def:continuousSystem-globallyAsymptoticallyStableOn}) for $s$, then
    $\varphi(x_{\mathrm{eq}})$ is globally asymptotically stable relative to $\varphi(C)$ for
    the system in the coordinates $z = \varphi(x)$
    (\cref{def:continuousSystem-changeCoordinates}). -/)
  (proof := /-- Stability transfers by
    \cref{lem:continuousSystem-stableOn-changeCoordinates-iff}, forward completeness by
    \cref{lem:continuousSystem-isForwardCompleteOn-changeCoordinates-iff}, and convergence
    because trajectories correspond
    (\cref{lem:continuousSystem-isTrajectoryOn-changeCoordinates-iff}) and $\varphi$ is
    continuous. -/)]
theorem GloballyAsymptoticallyStableOn.changeCoordinates
    (h : s.GloballyAsymptoticallyStableOn C x_eq) (φ : E ≃ᴬ[ℝ] E') :
    (s.changeCoordinates φ).GloballyAsymptoticallyStableOn (φ '' C) (φ x_eq) := by
  refine ⟨h.1.changeCoordinates φ, fun t₀ ht₀ => ?_⟩
  obtain ⟨hfc, hconv⟩ := h.2 t₀ ht₀
  exact ⟨isForwardCompleteOn_changeCoordinates_iff.mpr hfc, fun z hz hz₀ => tendsto_of_tendsto_symm
    (hconv _ (isTrajectoryOn_changeCoordinates_iff.mp hz) (symm_mem_of_mem_image hz₀))⟩

/-- Global asymptotic stability relative to a set does not depend on the coordinates. -/
@[blueprint "lem:continuousSystem-globallyAsymptoticallyStableOn-changeCoordinates-iff"
  (title := "Global asymptotic stability in new coordinates, relative to a set")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between Banach
    spaces and
    $s$ a system with no controls on $E$. For a set $C \subseteq E$, $\varphi(x_{\mathrm{eq}})$
    is globally asymptotically stable relative to $\varphi(C)$
    (\cref{def:continuousSystem-globallyAsymptoticallyStableOn}) for the system in the
    coordinates $z = \varphi(x)$ (\cref{def:continuousSystem-changeCoordinates}) if and only if
    $x_{\mathrm{eq}}$ is globally asymptotically stable relative to $C$ for $s$. -/)
  (proof := /-- Both directions are
    \cref{lem:continuousSystem-globallyAsymptoticallyStableOn-changeCoordinates}, for $\varphi$
    and for $\varphi^{-1}$, with
    \cref{lem:continuousSystem-changeCoordinates-changeCoordinates-symm}. -/)]
theorem globallyAsymptoticallyStableOn_changeCoordinates_iff {φ : E ≃ᴬ[ℝ] E'} :
    (s.changeCoordinates φ).GloballyAsymptoticallyStableOn (φ '' C) (φ x_eq) ↔
      s.GloballyAsymptoticallyStableOn C x_eq := by
  refine ⟨fun h => ?_, fun h => h.changeCoordinates φ⟩
  have := h.changeCoordinates φ.symm
  rwa [changeCoordinates_changeCoordinates_symm, φ.symm_image_image, φ.symm_apply_apply] at this

/-- Global asymptotic stability does not depend on the coordinates. -/
@[blueprint "lem:continuousSystem-globallyAsymptoticallyStable-changeCoordinates-iff"
  (title := "Global asymptotic stability in new coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between Banach
    spaces and
    $s$ a system with no controls on $E$. Then $\varphi(x_{\mathrm{eq}})$ is globally
    asymptotically stable (\cref{def:continuousSystem-globallyAsymptoticallyStable}) for the
    system in the coordinates $z = \varphi(x)$ (\cref{def:continuousSystem-changeCoordinates}) if
    and only if
    $x_{\mathrm{eq}}$ is globally asymptotically stable for $s$. -/)
  (proof := /-- The case $C = E$ of
    \cref{lem:continuousSystem-globallyAsymptoticallyStableOn-changeCoordinates-iff},
    since $\varphi(E) = E'$. -/)]
theorem globallyAsymptoticallyStable_changeCoordinates_iff {φ : E ≃ᴬ[ℝ] E'} :
    (s.changeCoordinates φ).GloballyAsymptoticallyStable (φ x_eq) ↔
      s.GloballyAsymptoticallyStable x_eq := by
  have h :=
    globallyAsymptoticallyStableOn_changeCoordinates_iff (s := s) (φ := φ) (C := univ) (x_eq :=
    x_eq)
  rwa [image_univ_of_surjective φ.surjective] at h

/-- Global asymptotic stability carries over to new coordinates. -/
@[blueprint "lem:continuousSystem-globallyAsymptoticallyStable-changeCoordinates"
  (title := "Global asymptotic stability carries over to new coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between
    Banach spaces and $s$ a system with no controls on $E$. If $x_{\mathrm{eq}}$ is globally
    asymptotically stable (\cref{def:continuousSystem-globallyAsymptoticallyStable}) for $s$,
    then $\varphi(x_{\mathrm{eq}})$ is globally asymptotically stable for the system in the
    coordinates $z = \varphi(x)$ (\cref{def:continuousSystem-changeCoordinates}). -/)
  (proof := /-- One direction of
    \cref{lem:continuousSystem-globallyAsymptoticallyStable-changeCoordinates-iff}. -/)]
theorem GloballyAsymptoticallyStable.changeCoordinates (h : s.GloballyAsymptoticallyStable x_eq)
    (φ : E ≃ᴬ[ℝ] E') :
    (s.changeCoordinates φ).GloballyAsymptoticallyStable (φ x_eq) :=
  globallyAsymptoticallyStable_changeCoordinates_iff.mpr h

/-- One inclusion of `regionOfAttractionWithin_changeCoordinates`. -/
private lemma mem_regionOfAttractionWithin_changeCoordinates_of {D : Set E} {x₀ : E}
    (h : x₀ ∈ s.regionOfAttractionWithin D C x_eq) (φ : E ≃ᴬ[ℝ] E') :
    φ x₀ ∈ (s.changeCoordinates φ).regionOfAttractionWithin (φ '' D) (φ '' C) (φ x_eq) := by
  have hD : ∀ {I : Set ℝ} {z : ℝ → E'}, MapsTo z I (φ '' D) →
      MapsTo (fun τ => φ.symm (z τ)) I D := fun hz τ hτ => symm_mem_of_mem_image (hz hτ)
  refine ⟨mem_image_of_mem φ h.1, fun t₀ ht₀ => ⟨fun t₁ z ht hz hz₀ hzD => ?_,
    fun z hz hz₀ hzD => ?_⟩⟩
  · obtain ⟨y, hy, hyD, hyx⟩ := (h.2 t₀ ht₀).1 t₁ _ ht (isTrajectoryOn_changeCoordinates_iff.mp hz)
      (by simp only [hz₀, φ.symm_apply_apply]) (hD hzD)
    refine ⟨fun t => φ (y t), hy.changeCoordinates φ, fun t ht => mem_image_of_mem φ
      (hyD ht), fun t ht => ?_⟩
    simp only [hyx ht, φ.apply_symm_apply]
  · exact tendsto_of_tendsto_symm ((h.2 t₀ ht₀).2 _ (isTrajectoryOn_changeCoordinates_iff.mp hz)
      (by simp only [hz₀, φ.symm_apply_apply]) (hD hzD))

/-- The region of attraction within a set, in new coordinates, is the image of the region of
attraction. -/
@[blueprint "lem:continuousSystem-regionOfAttractionWithin-changeCoordinates"
  (title := "The region of attraction within a set, in new coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between Banach
    spaces and
    $s$ a system with no controls on $E$. For sets $D, C \subseteq E$, the region of attraction
    of $\varphi(x_{\mathrm{eq}})$ within $\varphi(D)$ relative to $\varphi(C)$
    (\cref{def:continuousSystem-regionOfAttractionWithin}) for the system in the coordinates $z
    = \varphi(x)$ (\cref{def:continuousSystem-changeCoordinates}) is the image under $\varphi$ of
    the region
    of attraction of $x_{\mathrm{eq}}$ within $D$ relative to $C$ for $s$. -/)
  (proof := /-- Trajectories of the two systems correspond
    (\cref{lem:continuousSystem-isTrajectoryOn-changeCoordinates-iff}), they stay in $\varphi(D)$
    exactly when
    their preimages stay in $D$, and $\varphi$ is continuous. This gives one inclusion; the
    other is the same inclusion for $\varphi^{-1}$
    (\cref{lem:continuousSystem-changeCoordinates-changeCoordinates-symm}). -/)]
theorem regionOfAttractionWithin_changeCoordinates {φ : E ≃ᴬ[ℝ] E'} {D : Set E} :
    (s.changeCoordinates φ).regionOfAttractionWithin (φ '' D) (φ '' C) (φ x_eq) =
      φ '' s.regionOfAttractionWithin D C x_eq := by
  refine Subset.antisymm (fun z hz => ?_) (image_subset_iff.mpr fun x hx =>
    mem_regionOfAttractionWithin_changeCoordinates_of hx φ)
  have := mem_regionOfAttractionWithin_changeCoordinates_of hz φ.symm
  rw [changeCoordinates_changeCoordinates_symm, φ.symm_image_image, φ.symm_image_image,
    φ.symm_apply_apply] at this
  exact ⟨φ.symm z, this, φ.apply_symm_apply z⟩

/-- The region of attraction in new coordinates is the image of the region of attraction. -/
@[blueprint "lem:continuousSystem-regionOfAttraction-changeCoordinates"
  (title := "The region of attraction in new coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between Banach
    spaces and
    $s$ a system with no controls on $E$. For a set $C \subseteq E$, the region of attraction of
    $\varphi(x_{\mathrm{eq}})$ relative to $\varphi(C)$
    (\cref{def:continuousSystem-regionOfAttraction}) for the system in the coordinates $z =
    \varphi(x)$ (\cref{def:continuousSystem-changeCoordinates}) is the image under $\varphi$ of the
    region of
    attraction of $x_{\mathrm{eq}}$ relative to $C$ for $s$. -/)
  (proof := /-- The case $D = E$ of
    \cref{lem:continuousSystem-regionOfAttractionWithin-changeCoordinates}, since
    $\varphi(E) = E'$. -/)]
theorem regionOfAttraction_changeCoordinates {φ : E ≃ᴬ[ℝ] E'} :
    (s.changeCoordinates φ).regionOfAttraction (φ '' C)
      (φ x_eq) = φ '' s.regionOfAttraction C x_eq := by
  have h :=
    regionOfAttractionWithin_changeCoordinates (s := s) (φ := φ) (C := C) (x_eq := x_eq) (D := univ)
  rwa [image_univ_of_surjective φ.surjective] at h

/-- A convergence time that is uniform from a ball gives one in new coordinates, from a ball whose
radius is smaller by a fixed factor. -/
private lemma exists_hasUniformConvergenceTimeOn_changeCoordinates_of (φ : E ≃ᴬ[ℝ] E') (C : Set E)
    (x_eq : E) :
    ∃ b > (0 : ℝ), ∀ {s : ContinuousSystem E Unit} {c : ℝ},
      s.HasUniformConvergenceTimeOn C x_eq c →
      (s.changeCoordinates φ).HasUniformConvergenceTimeOn (φ '' C) (φ x_eq) (c / b) := by
  obtain ⟨a, ha, b, hb, hab, hba⟩ := exists_norm_bounds φ x_eq
  refine ⟨b, hb, fun {s c} h η hη => ?_⟩
  obtain ⟨T, hT, hs⟩ := h (η / a) (div_pos hη ha)
  refine ⟨T, hT, fun t₀ ht₀ t₁ z hz hz₀ hzc t ht => ?_⟩
  have hx := hs t₀ ht₀ t₁ _ (isTrajectoryOn_changeCoordinates_iff.mp hz) (symm_mem_of_mem_image hz₀)
    ((hba _).trans_lt ((lt_div_iff₀' hb).mp hzc)) t ht
  exact (hab _).trans_lt ((lt_div_iff₀' ha).mp hx)

/-- Uniform asymptotic stability carries over to new coordinates, relative to a set. -/
@[blueprint "lem:continuousSystem-uniformlyAsymptoticallyStableOn-changeCoordinates"
  (title := "Uniform asymptotic stability carries over to new coordinates, relative to a set")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between
    Banach spaces and $s$ a system with no controls on $E$. If $x_{\mathrm{eq}}$ is uniformly
    asymptotically stable relative to a set $C \subseteq E$
    (\cref{def:continuousSystem-uniformlyAsymptoticallyStableOn}) for $s$, then
    $\varphi(x_{\mathrm{eq}})$ is uniformly asymptotically stable relative to $\varphi(C)$ for
    the system in the coordinates $z = \varphi(x)$
    (\cref{def:continuousSystem-changeCoordinates}). -/)
  (proof := /-- Uniform stability transfers by
    \cref{lem:continuousSystem-uniformlyStableOn-changeCoordinates-iff}. A uniform convergence
    time from a ball of radius $c$ gives one in the new coordinates from a ball of radius $c /
    b$, with $b$ a Lipschitz constant of $\varphi^{-1}$. -/)]
theorem UniformlyAsymptoticallyStableOn.changeCoordinates
    (h : s.UniformlyAsymptoticallyStableOn C x_eq) (φ : E ≃ᴬ[ℝ] E') :
    (s.changeCoordinates φ).UniformlyAsymptoticallyStableOn (φ '' C) (φ x_eq) := by
  obtain ⟨b, hb, hT⟩ := exists_hasUniformConvergenceTimeOn_changeCoordinates_of φ C x_eq
  obtain ⟨c, hc, hct⟩ := h.2
  exact ⟨h.1.changeCoordinates φ, c / b, div_pos hc hb, hT hct⟩

/-- Uniform asymptotic stability relative to a set does not depend on the coordinates. -/
@[blueprint "lem:continuousSystem-uniformlyAsymptoticallyStableOn-changeCoordinates-iff"
  (title := "Uniform asymptotic stability in new coordinates, relative to a set")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between Banach
    spaces and
    $s$ a system with no controls on $E$. For a set $C \subseteq E$, $\varphi(x_{\mathrm{eq}})$
    is uniformly asymptotically stable relative to $\varphi(C)$
    (\cref{def:continuousSystem-uniformlyAsymptoticallyStableOn}) for the system in the
    coordinates $z = \varphi(x)$ (\cref{def:continuousSystem-changeCoordinates}) if and only if
    $x_{\mathrm{eq}}$ is uniformly asymptotically stable relative to $C$ for $s$. -/)
  (proof := /-- Both directions are
    \cref{lem:continuousSystem-uniformlyAsymptoticallyStableOn-changeCoordinates}, for $\varphi$
    and for $\varphi^{-1}$, with
    \cref{lem:continuousSystem-changeCoordinates-changeCoordinates-symm}. -/)]
theorem uniformlyAsymptoticallyStableOn_changeCoordinates_iff {φ : E ≃ᴬ[ℝ] E'} :
    (s.changeCoordinates φ).UniformlyAsymptoticallyStableOn (φ '' C) (φ x_eq) ↔
      s.UniformlyAsymptoticallyStableOn C x_eq := by
  refine ⟨fun h => ?_, fun h => h.changeCoordinates φ⟩
  have := h.changeCoordinates φ.symm
  rwa [changeCoordinates_changeCoordinates_symm, φ.symm_image_image, φ.symm_apply_apply] at this

/-- Uniform asymptotic stability does not depend on the coordinates. -/
@[blueprint "lem:continuousSystem-uniformlyAsymptoticallyStable-changeCoordinates-iff"
  (title := "Uniform asymptotic stability in new coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between Banach
    spaces and
    $s$ a system with no controls on $E$. Then $\varphi(x_{\mathrm{eq}})$ is uniformly
    asymptotically stable (\cref{def:continuousSystem-uniformlyAsymptoticallyStable}) for the
    system in the coordinates $z = \varphi(x)$ (\cref{def:continuousSystem-changeCoordinates}) if
    and only if
    $x_{\mathrm{eq}}$ is uniformly asymptotically stable for $s$. -/)
  (proof := /-- The case $C = E$ of
    \cref{lem:continuousSystem-uniformlyAsymptoticallyStableOn-changeCoordinates-iff},
    since $\varphi(E) = E'$. -/)]
theorem uniformlyAsymptoticallyStable_changeCoordinates_iff {φ : E ≃ᴬ[ℝ] E'} :
    (s.changeCoordinates φ).UniformlyAsymptoticallyStable (φ x_eq) ↔
      s.UniformlyAsymptoticallyStable x_eq := by
  have h :=
    uniformlyAsymptoticallyStableOn_changeCoordinates_iff (s := s) (φ := φ) (C := univ) (x_eq :=
    x_eq)
  rwa [image_univ_of_surjective φ.surjective] at h

/-- Uniform asymptotic stability carries over to new coordinates. -/
@[blueprint "lem:continuousSystem-uniformlyAsymptoticallyStable-changeCoordinates"
  (title := "Uniform asymptotic stability carries over to new coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between
    Banach spaces and $s$ a system with no controls on $E$. If $x_{\mathrm{eq}}$ is uniformly
    asymptotically stable (\cref{def:continuousSystem-uniformlyAsymptoticallyStable}) for $s$,
    then $\varphi(x_{\mathrm{eq}})$ is uniformly asymptotically stable for the system in the
    coordinates $z = \varphi(x)$ (\cref{def:continuousSystem-changeCoordinates}). -/)
  (proof := /-- One direction of
    \cref{lem:continuousSystem-uniformlyAsymptoticallyStable-changeCoordinates-iff}. -/)]
theorem UniformlyAsymptoticallyStable.changeCoordinates (h : s.UniformlyAsymptoticallyStable x_eq)
    (φ : E ≃ᴬ[ℝ] E') :
    (s.changeCoordinates φ).UniformlyAsymptoticallyStable (φ x_eq) :=
  uniformlyAsymptoticallyStable_changeCoordinates_iff.mpr h

/-- Global uniform asymptotic stability carries over to new coordinates, relative to a set. -/
@[blueprint "lem:continuousSystem-globallyUniformlyAsymptoticallyStableOn-changeCoordinates"
  (title := "Global uniform asymptotic stability carries over, relative to a set")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between
    Banach spaces and $s$ a system with no controls on $E$. If $x_{\mathrm{eq}}$ is globally
    uniformly asymptotically stable relative to a set $C \subseteq E$
    (\cref{def:continuousSystem-globallyUniformlyAsymptoticallyStableOn}) for $s$, then
    $\varphi(x_{\mathrm{eq}})$ is globally uniformly asymptotically stable relative to
    $\varphi(C)$ for the system in the coordinates $z = \varphi(x)$
    (\cref{def:continuousSystem-changeCoordinates}). -/)
  (proof := /-- Global uniform stability transfers by
    \cref{lem:continuousSystem-globallyUniformlyStableOn-changeCoordinates-iff}. A uniform
    convergence time from the ball of radius $c b$ gives one in the new coordinates from the
    ball of radius $c$, with $b$ a Lipschitz constant of $\varphi^{-1}$. -/)]
theorem GloballyUniformlyAsymptoticallyStableOn.changeCoordinates
    (h : s.GloballyUniformlyAsymptoticallyStableOn C x_eq) (φ : E ≃ᴬ[ℝ] E') :
    (s.changeCoordinates φ).GloballyUniformlyAsymptoticallyStableOn (φ '' C) (φ x_eq) := by
  obtain ⟨b, hb, hT⟩ := exists_hasUniformConvergenceTimeOn_changeCoordinates_of φ C x_eq
  refine ⟨h.1.changeCoordinates φ, fun c hc => ?_⟩
  have := hT (h.2 (c * b) (by positivity))
  rwa [mul_div_cancel_right₀ c hb.ne'] at this

/-- Global uniform asymptotic stability relative to a set does not depend on the coordinates. -/
@[blueprint "lem:continuousSystem-globallyUniformlyAsymptoticallyStableOn-changeCoordinates-iff"
  (title := "Global uniform asymptotic stability in new coordinates, relative to a set")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between Banach
    spaces and
    $s$ a system with no controls on $E$. For a set $C \subseteq E$, $\varphi(x_{\mathrm{eq}})$
    is globally uniformly asymptotically stable relative to $\varphi(C)$
    (\cref{def:continuousSystem-globallyUniformlyAsymptoticallyStableOn}) for the system in the
    coordinates $z = \varphi(x)$ (\cref{def:continuousSystem-changeCoordinates}) if and only if
    $x_{\mathrm{eq}}$ is globally uniformly asymptotically stable relative to $C$ for $s$. -/)
  (proof := /-- Both directions are
    \cref{lem:continuousSystem-globallyUniformlyAsymptoticallyStableOn-changeCoordinates}, for
    $\varphi$ and for $\varphi^{-1}$, with
    \cref{lem:continuousSystem-changeCoordinates-changeCoordinates-symm}. -/)]
theorem globallyUniformlyAsymptoticallyStableOn_changeCoordinates_iff {φ : E ≃ᴬ[ℝ] E'} :
    (s.changeCoordinates φ).GloballyUniformlyAsymptoticallyStableOn (φ '' C) (φ x_eq) ↔
      s.GloballyUniformlyAsymptoticallyStableOn C x_eq := by
  refine ⟨fun h => ?_, fun h => h.changeCoordinates φ⟩
  have := h.changeCoordinates φ.symm
  rwa [changeCoordinates_changeCoordinates_symm, φ.symm_image_image, φ.symm_apply_apply] at this

/-- Global uniform asymptotic stability does not depend on the coordinates. -/
@[blueprint "lem:continuousSystem-globallyUniformlyAsymptoticallyStable-changeCoordinates-iff"
  (title := "Global uniform asymptotic stability in new coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between Banach
    spaces and
    $s$ a system with no controls on $E$. Then $\varphi(x_{\mathrm{eq}})$ is globally uniformly
    asymptotically stable (\cref{def:continuousSystem-globallyUniformlyAsymptoticallyStable})
    for the system in the coordinates $z = \varphi(x)$
    (\cref{def:continuousSystem-changeCoordinates}) if and
    only if $x_{\mathrm{eq}}$ is globally uniformly asymptotically stable for $s$. -/)
  (proof := /-- The case $C = E$ of
    \cref{lem:continuousSystem-globallyUniformlyAsymptoticallyStableOn-changeCoordinates-iff}, since
    $\varphi(E) = E'$. -/)]
theorem globallyUniformlyAsymptoticallyStable_changeCoordinates_iff {φ : E ≃ᴬ[ℝ] E'} :
    (s.changeCoordinates φ).GloballyUniformlyAsymptoticallyStable (φ x_eq) ↔
      s.GloballyUniformlyAsymptoticallyStable x_eq := by
  have h :=
    globallyUniformlyAsymptoticallyStableOn_changeCoordinates_iff (s := s) (φ := φ) (C := univ)
    (x_eq := x_eq)
  rwa [image_univ_of_surjective φ.surjective] at h

/-- Global uniform asymptotic stability carries over to new coordinates. -/
@[blueprint "lem:continuousSystem-globallyUniformlyAsymptoticallyStable-changeCoordinates"
  (title := "Global uniform asymptotic stability carries over to new coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between
    Banach spaces and $s$ a system with no controls on $E$. If $x_{\mathrm{eq}}$ is globally
    uniformly asymptotically stable
    (\cref{def:continuousSystem-globallyUniformlyAsymptoticallyStable}) for $s$, then
    $\varphi(x_{\mathrm{eq}})$ is globally uniformly asymptotically stable for the system in the
    coordinates $z = \varphi(x)$ (\cref{def:continuousSystem-changeCoordinates}). -/)
  (proof := /-- One direction of
    \cref{lem:continuousSystem-globallyUniformlyAsymptoticallyStable-changeCoordinates-iff}. -/)]
theorem GloballyUniformlyAsymptoticallyStable.changeCoordinates
    (h : s.GloballyUniformlyAsymptoticallyStable x_eq) (φ : E ≃ᴬ[ℝ] E') :
    (s.changeCoordinates φ).GloballyUniformlyAsymptoticallyStable (φ x_eq) :=
  globallyUniformlyAsymptoticallyStable_changeCoordinates_iff.mpr h

/-! ### Exponential stability -/

/-- Local exponential stability carries over to new coordinates, relative to a set. -/
@[blueprint "lem:continuousSystem-locallyExponentiallyStableOn-changeCoordinates"
  (title := "Local exponential stability carries over to new coordinates, relative to a set")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between
    Banach spaces and $s$ a system with no controls on $E$. If $x_{\mathrm{eq}}$ is locally
    exponentially stable relative to a set $C \subseteq E$
    (\cref{def:continuousSystem-locallyExponentiallyStableOn}) for $s$, then
    $\varphi(x_{\mathrm{eq}})$ is locally exponentially stable relative to $\varphi(C)$ for the
    system in the coordinates $z = \varphi(x)$ (\cref{def:continuousSystem-changeCoordinates}). -/)
  (proof := /-- Trajectories of the two systems correspond
    (\cref{lem:continuousSystem-isTrajectoryOn-changeCoordinates-iff}), and $\varphi$ and
    $\varphi^{-1}$ are Lipschitz, so the distance to $\varphi(x_{\mathrm{eq}})$ and the distance
    of the preimage to $x_{\mathrm{eq}}$ bound each other up to constant factors; the constants
    of the definition are rescaled. -/)]
theorem LocallyExponentiallyStableOn.changeCoordinates (h : s.LocallyExponentiallyStableOn C x_eq)
    (φ : E ≃ᴬ[ℝ] E') :
    (s.changeCoordinates φ).LocallyExponentiallyStableOn (φ '' C) (φ x_eq) := by
  obtain ⟨a, ha, b, hb, hab, hba⟩ := exists_norm_bounds φ x_eq
  obtain ⟨c, hc, k, hk, γ, hγ, hs⟩ := h
  refine ⟨c / b, div_pos hc hb, a * k * b, by positivity, γ, hγ,
    fun t₀ ht₀ t₁ z hz hz₀ hzc t ht => ?_⟩
  have hx := hs t₀ ht₀ t₁ _ (isTrajectoryOn_changeCoordinates_iff.mp hz) (symm_mem_of_mem_image hz₀)
    ((hba _).trans_lt ((lt_div_iff₀' hb).mp hzc)) t ht
  calc ‖z t - φ x_eq‖ ≤ a * ‖φ.symm (z t) - x_eq‖ := hab _
    _ ≤ a * (k * (b * ‖z t₀ - φ x_eq‖) * Real.exp (-γ * (t - t₀))) := by
      gcongr; exact hx.trans (by gcongr; exact hba _)
    _ = a * k * b * ‖z t₀ - φ x_eq‖ * Real.exp (-γ * (t - t₀)) := by ring

/-- Local exponential stability relative to a set does not depend on the coordinates. -/
@[blueprint "lem:continuousSystem-locallyExponentiallyStableOn-changeCoordinates-iff"
  (title := "Local exponential stability in new coordinates, relative to a set")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between Banach
    spaces and
    $s$ a system with no controls on $E$. For a set $C \subseteq E$, $\varphi(x_{\mathrm{eq}})$
    is locally exponentially stable relative to $\varphi(C)$
    (\cref{def:continuousSystem-locallyExponentiallyStableOn}) for the system in the coordinates
    $z = \varphi(x)$ (\cref{def:continuousSystem-changeCoordinates}) if and only if
    $x_{\mathrm{eq}}$ is
    locally exponentially stable relative to $C$ for $s$. -/)
  (proof := /-- Both directions are
    \cref{lem:continuousSystem-locallyExponentiallyStableOn-changeCoordinates}, for $\varphi$
    and for $\varphi^{-1}$, with
    \cref{lem:continuousSystem-changeCoordinates-changeCoordinates-symm}. -/)]
theorem locallyExponentiallyStableOn_changeCoordinates_iff {φ : E ≃ᴬ[ℝ] E'} :
    (s.changeCoordinates φ).LocallyExponentiallyStableOn (φ '' C) (φ x_eq) ↔
      s.LocallyExponentiallyStableOn C x_eq := by
  refine ⟨fun h => ?_, fun h => h.changeCoordinates φ⟩
  have := h.changeCoordinates φ.symm
  rwa [changeCoordinates_changeCoordinates_symm, φ.symm_image_image, φ.symm_apply_apply] at this

/-- Local exponential stability does not depend on the coordinates. -/
@[blueprint "lem:continuousSystem-locallyExponentiallyStable-changeCoordinates-iff"
  (title := "Local exponential stability in new coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between Banach
    spaces and
    $s$ a system with no controls on $E$. Then $\varphi(x_{\mathrm{eq}})$ is locally
    exponentially stable (\cref{def:continuousSystem-locallyExponentiallyStable}) for the system
    in the coordinates $z = \varphi(x)$ (\cref{def:continuousSystem-changeCoordinates}) if and only
    if
    $x_{\mathrm{eq}}$ is locally exponentially stable for $s$. -/)
  (proof := /-- The case $C = E$ of
    \cref{lem:continuousSystem-locallyExponentiallyStableOn-changeCoordinates-iff}, since
    $\varphi(E) = E'$. -/)]
theorem locallyExponentiallyStable_changeCoordinates_iff {φ : E ≃ᴬ[ℝ] E'} :
    (s.changeCoordinates φ).LocallyExponentiallyStable (φ x_eq) ↔
      s.LocallyExponentiallyStable x_eq := by
  have h :=
    locallyExponentiallyStableOn_changeCoordinates_iff (s := s) (φ := φ) (C := univ) (x_eq := x_eq)
  rwa [image_univ_of_surjective φ.surjective] at h

/-- Local exponential stability carries over to new coordinates. -/
@[blueprint "lem:continuousSystem-locallyExponentiallyStable-changeCoordinates"
  (title := "Local exponential stability carries over to new coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between
    Banach spaces and $s$ a system with no controls on $E$. If $x_{\mathrm{eq}}$ is locally
    exponentially stable (\cref{def:continuousSystem-locallyExponentiallyStable}) for $s$, then
    $\varphi(x_{\mathrm{eq}})$ is locally exponentially stable for the system in the coordinates
    $z = \varphi(x)$ (\cref{def:continuousSystem-changeCoordinates}). -/)
  (proof := /-- One direction of
    \cref{lem:continuousSystem-locallyExponentiallyStable-changeCoordinates-iff}. -/)]
theorem LocallyExponentiallyStable.changeCoordinates (h : s.LocallyExponentiallyStable x_eq)
    (φ : E ≃ᴬ[ℝ] E') :
    (s.changeCoordinates φ).LocallyExponentiallyStable (φ x_eq) :=
  locallyExponentiallyStable_changeCoordinates_iff.mpr h

/-- Global exponential stability carries over to new coordinates, relative to a set. -/
@[blueprint "lem:continuousSystem-globallyExponentiallyStableOn-changeCoordinates"
  (title := "Global exponential stability carries over to new coordinates, relative to a set")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between
    Banach spaces and $s$ a system with no controls on $E$. If $x_{\mathrm{eq}}$ is globally
    exponentially stable relative to a set $C \subseteq E$
    (\cref{def:continuousSystem-globallyExponentiallyStableOn}) for $s$, then
    $\varphi(x_{\mathrm{eq}})$ is globally exponentially stable relative to $\varphi(C)$ for the
    system in the coordinates $z = \varphi(x)$ (\cref{def:continuousSystem-changeCoordinates}). -/)
  (proof := /-- Trajectories of the two systems correspond
    (\cref{lem:continuousSystem-isTrajectoryOn-changeCoordinates-iff}), and $\varphi$ and
    $\varphi^{-1}$ are Lipschitz, so the distance to $\varphi(x_{\mathrm{eq}})$ and the distance
    of the preimage to $x_{\mathrm{eq}}$ bound each other up to constant factors; the constants
    of the definition are rescaled. -/)]
theorem GloballyExponentiallyStableOn.changeCoordinates
    (h : s.GloballyExponentiallyStableOn C x_eq) (φ : E ≃ᴬ[ℝ] E') :
    (s.changeCoordinates φ).GloballyExponentiallyStableOn (φ '' C) (φ x_eq) := by
  obtain ⟨a, ha, b, hb, hab, hba⟩ := exists_norm_bounds φ x_eq
  obtain ⟨k, hk, γ, hγ, hs⟩ := h
  refine ⟨a * k * b, by positivity, γ, hγ, fun t₀ ht₀ t₁ z hz hz₀ t ht => ?_⟩
  have hx :=
    hs t₀ ht₀ t₁ _ (isTrajectoryOn_changeCoordinates_iff.mp hz) (symm_mem_of_mem_image hz₀) t ht
  calc ‖z t - φ x_eq‖ ≤ a * ‖φ.symm (z t) - x_eq‖ := hab _
    _ ≤ a * (k * (b * ‖z t₀ - φ x_eq‖) * Real.exp (-γ * (t - t₀))) := by
      gcongr; exact hx.trans (by gcongr; exact hba _)
    _ = a * k * b * ‖z t₀ - φ x_eq‖ * Real.exp (-γ * (t - t₀)) := by ring

/-- Global exponential stability relative to a set does not depend on the coordinates. -/
@[blueprint "lem:continuousSystem-globallyExponentiallyStableOn-changeCoordinates-iff"
  (title := "Global exponential stability in new coordinates, relative to a set")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between Banach
    spaces and
    $s$ a system with no controls on $E$. For a set $C \subseteq E$, $\varphi(x_{\mathrm{eq}})$
    is globally exponentially stable relative to $\varphi(C)$
    (\cref{def:continuousSystem-globallyExponentiallyStableOn}) for the system in the
    coordinates $z = \varphi(x)$ (\cref{def:continuousSystem-changeCoordinates}) if and only if
    $x_{\mathrm{eq}}$ is globally exponentially stable relative to $C$ for $s$. -/)
  (proof := /-- Both directions are
    \cref{lem:continuousSystem-globallyExponentiallyStableOn-changeCoordinates}, for $\varphi$
    and for $\varphi^{-1}$, with
    \cref{lem:continuousSystem-changeCoordinates-changeCoordinates-symm}. -/)]
theorem globallyExponentiallyStableOn_changeCoordinates_iff {φ : E ≃ᴬ[ℝ] E'} :
    (s.changeCoordinates φ).GloballyExponentiallyStableOn (φ '' C) (φ x_eq) ↔
      s.GloballyExponentiallyStableOn C x_eq := by
  refine ⟨fun h => ?_, fun h => h.changeCoordinates φ⟩
  have := h.changeCoordinates φ.symm
  rwa [changeCoordinates_changeCoordinates_symm, φ.symm_image_image, φ.symm_apply_apply] at this

/-- Global exponential stability does not depend on the coordinates. -/
@[blueprint "lem:continuousSystem-globallyExponentiallyStable-changeCoordinates-iff"
  (title := "Global exponential stability in new coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between Banach
    spaces and
    $s$ a system with no controls on $E$. Then $\varphi(x_{\mathrm{eq}})$ is globally
    exponentially stable (\cref{def:continuousSystem-globallyExponentiallyStable}) for the
    system in the coordinates $z = \varphi(x)$ (\cref{def:continuousSystem-changeCoordinates}) if
    and only if
    $x_{\mathrm{eq}}$ is globally exponentially stable for $s$. -/)
  (proof := /-- The case $C = E$ of
    \cref{lem:continuousSystem-globallyExponentiallyStableOn-changeCoordinates-iff}, since
    $\varphi(E) = E'$. -/)]
theorem globallyExponentiallyStable_changeCoordinates_iff {φ : E ≃ᴬ[ℝ] E'} :
    (s.changeCoordinates φ).GloballyExponentiallyStable (φ x_eq) ↔
      s.GloballyExponentiallyStable x_eq := by
  have h :=
    globallyExponentiallyStableOn_changeCoordinates_iff (s := s) (φ := φ) (C := univ) (x_eq := x_eq)
  rwa [image_univ_of_surjective φ.surjective] at h

/-- Global exponential stability carries over to new coordinates. -/
@[blueprint "lem:continuousSystem-globallyExponentiallyStable-changeCoordinates"
  (title := "Global exponential stability carries over to new coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between
    Banach spaces and $s$ a system with no controls on $E$. If $x_{\mathrm{eq}}$ is globally
    exponentially stable (\cref{def:continuousSystem-globallyExponentiallyStable}) for $s$, then
    $\varphi(x_{\mathrm{eq}})$ is globally exponentially stable for the system in the
    coordinates $z = \varphi(x)$ (\cref{def:continuousSystem-changeCoordinates}). -/)
  (proof := /-- One direction of
    \cref{lem:continuousSystem-globallyExponentiallyStable-changeCoordinates-iff}. -/)]
theorem GloballyExponentiallyStable.changeCoordinates (h : s.GloballyExponentiallyStable x_eq)
    (φ : E ≃ᴬ[ℝ] E') :
    (s.changeCoordinates φ).GloballyExponentiallyStable (φ x_eq) :=
  globallyExponentiallyStable_changeCoordinates_iff.mpr h

/-- Nonuniform exponential stability carries over to new coordinates, relative to a set. -/
@[blueprint "lem:continuousSystem-nonuniformlyExponentiallyStableOn-changeCoordinates"
  (title := "Nonuniform exponential stability carries over to new coordinates, relative to a set")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between
    Banach spaces and $s$ a system with no controls on $E$. If $x_{\mathrm{eq}}$ is nonuniformly
    exponentially stable relative to a set $C \subseteq E$
    (\cref{def:continuousSystem-nonuniformlyExponentiallyStableOn}) for $s$, then
    $\varphi(x_{\mathrm{eq}})$ is nonuniformly exponentially stable relative to $\varphi(C)$ for
    the system in the coordinates $z = \varphi(x)$
    (\cref{def:continuousSystem-changeCoordinates}). -/)
  (proof := /-- Trajectories of the two systems correspond
    (\cref{lem:continuousSystem-isTrajectoryOn-changeCoordinates-iff}), and $\varphi$ and
    $\varphi^{-1}$ are Lipschitz, so the distance to $\varphi(x_{\mathrm{eq}})$ and the distance
    of the preimage to $x_{\mathrm{eq}}$ bound each other up to constant factors; the constants
    of the definition are rescaled. -/)]
theorem NonuniformlyExponentiallyStableOn.changeCoordinates
    (h : s.NonuniformlyExponentiallyStableOn C x_eq) (φ : E ≃ᴬ[ℝ] E') :
    (s.changeCoordinates φ).NonuniformlyExponentiallyStableOn (φ '' C) (φ x_eq) := by
  obtain ⟨a, ha, b, hb, hab, hba⟩ := exists_norm_bounds φ x_eq
  intro t₀ ht₀
  obtain ⟨k, hk, γ, hγ, hs⟩ := h t₀ ht₀
  refine ⟨a * k * b, by positivity, γ, hγ, fun t₁ z hz hz₀ t ht => ?_⟩
  have hx := hs t₁ _ (isTrajectoryOn_changeCoordinates_iff.mp hz) (symm_mem_of_mem_image hz₀) t ht
  calc ‖z t - φ x_eq‖ ≤ a * ‖φ.symm (z t) - x_eq‖ := hab _
    _ ≤ a * (k * (b * ‖z t₀ - φ x_eq‖) * Real.exp (-γ * (t - t₀))) := by
      gcongr; exact hx.trans (by gcongr; exact hba _)
    _ = a * k * b * ‖z t₀ - φ x_eq‖ * Real.exp (-γ * (t - t₀)) := by ring

/-- Nonuniform exponential stability relative to a set does not depend on the coordinates. -/
@[blueprint "lem:continuousSystem-nonuniformlyExponentiallyStableOn-changeCoordinates-iff"
  (title := "Nonuniform exponential stability in new coordinates, relative to a set")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between Banach
    spaces and
    $s$ a system with no controls on $E$. For a set $C \subseteq E$, $\varphi(x_{\mathrm{eq}})$
    is nonuniformly exponentially stable relative to $\varphi(C)$
    (\cref{def:continuousSystem-nonuniformlyExponentiallyStableOn}) for the system in the
    coordinates $z = \varphi(x)$ (\cref{def:continuousSystem-changeCoordinates}) if and only if
    $x_{\mathrm{eq}}$ is nonuniformly exponentially stable relative to $C$ for $s$. -/)
  (proof := /-- Both directions are
    \cref{lem:continuousSystem-nonuniformlyExponentiallyStableOn-changeCoordinates}, for
    $\varphi$ and for $\varphi^{-1}$, with
    \cref{lem:continuousSystem-changeCoordinates-changeCoordinates-symm}. -/)]
theorem nonuniformlyExponentiallyStableOn_changeCoordinates_iff {φ : E ≃ᴬ[ℝ] E'} :
    (s.changeCoordinates φ).NonuniformlyExponentiallyStableOn (φ '' C) (φ x_eq) ↔
      s.NonuniformlyExponentiallyStableOn C x_eq := by
  refine ⟨fun h => ?_, fun h => h.changeCoordinates φ⟩
  have := h.changeCoordinates φ.symm
  rwa [changeCoordinates_changeCoordinates_symm, φ.symm_image_image, φ.symm_apply_apply] at this

/-- Nonuniform exponential stability does not depend on the coordinates. -/
@[blueprint "lem:continuousSystem-nonuniformlyExponentiallyStable-changeCoordinates-iff"
  (title := "Nonuniform exponential stability in new coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between Banach
    spaces and
    $s$ a system with no controls on $E$. Then $\varphi(x_{\mathrm{eq}})$ is nonuniformly
    exponentially stable (\cref{def:continuousSystem-nonuniformlyExponentiallyStable}) for the
    system in the coordinates $z = \varphi(x)$ (\cref{def:continuousSystem-changeCoordinates}) if
    and only if
    $x_{\mathrm{eq}}$ is nonuniformly exponentially stable for $s$. -/)
  (proof := /-- The case $C = E$ of
    \cref{lem:continuousSystem-nonuniformlyExponentiallyStableOn-changeCoordinates-iff},
    since $\varphi(E) = E'$. -/)]
theorem nonuniformlyExponentiallyStable_changeCoordinates_iff {φ : E ≃ᴬ[ℝ] E'} :
    (s.changeCoordinates φ).NonuniformlyExponentiallyStable (φ x_eq) ↔
      s.NonuniformlyExponentiallyStable x_eq := by
  have h :=
    nonuniformlyExponentiallyStableOn_changeCoordinates_iff (s := s) (φ := φ) (C := univ) (x_eq :=
    x_eq)
  rwa [image_univ_of_surjective φ.surjective] at h

/-- Nonuniform exponential stability carries over to new coordinates. -/
@[blueprint "lem:continuousSystem-nonuniformlyExponentiallyStable-changeCoordinates"
  (title := "Nonuniform exponential stability carries over to new coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between
    Banach spaces and $s$ a system with no controls on $E$. If $x_{\mathrm{eq}}$ is nonuniformly
    exponentially stable (\cref{def:continuousSystem-nonuniformlyExponentiallyStable}) for $s$,
    then $\varphi(x_{\mathrm{eq}})$ is nonuniformly exponentially stable for the system in the
    coordinates $z = \varphi(x)$ (\cref{def:continuousSystem-changeCoordinates}). -/)
  (proof := /-- One direction of
    \cref{lem:continuousSystem-nonuniformlyExponentiallyStable-changeCoordinates-iff}. -/)]
theorem NonuniformlyExponentiallyStable.changeCoordinates
    (h : s.NonuniformlyExponentiallyStable x_eq) (φ : E ≃ᴬ[ℝ] E') :
    (s.changeCoordinates φ).NonuniformlyExponentiallyStable (φ x_eq) :=
  nonuniformlyExponentiallyStable_changeCoordinates_iff.mpr h

/-- Exponential stability with a given rate carries over to new coordinates, relative to a set. -/
@[blueprint "lem:continuousSystem-globallyExponentiallyStableWithRateOn-changeCoordinates"
  (title := "Exponential stability with a given rate carries over, relative to a set")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between
    Banach spaces and $s$ a system with no controls on $E$. If $x_{\mathrm{eq}}$ is globally
    exponentially stable with rate $c$ relative to a set $C \subseteq E$
    (\cref{def:continuousSystem-globallyExponentiallyStableWithRateOn}) for $s$, then
    $\varphi(x_{\mathrm{eq}})$ is globally exponentially stable with rate $c$ relative to
    $\varphi(C)$ for the system in the coordinates $z = \varphi(x)$
    (\cref{def:continuousSystem-changeCoordinates}). -/)
  (proof := /-- Trajectories of the two systems correspond
    (\cref{lem:continuousSystem-isTrajectoryOn-changeCoordinates-iff}), and $\varphi$ and
    $\varphi^{-1}$ are Lipschitz, so the distance to $\varphi(x_{\mathrm{eq}})$ and the distance
    of the preimage to $x_{\mathrm{eq}}$ bound each other up to constant factors; the constants
    of the definition are rescaled. -/)]
theorem GloballyExponentiallyStableWithRateOn.changeCoordinates {c : ℝ}
    (h : s.GloballyExponentiallyStableWithRateOn C x_eq c) (φ : E ≃ᴬ[ℝ] E') :
    (s.changeCoordinates φ).GloballyExponentiallyStableWithRateOn (φ '' C) (φ x_eq) c := by
  obtain ⟨a, ha, b, hb, hab, hba⟩ := exists_norm_bounds φ x_eq
  obtain ⟨k, hk, hs⟩ := h
  refine ⟨a * k * b, by positivity, fun t₀ ht₀ t₁ z hz hz₀ t ht => ?_⟩
  have hx :=
    hs t₀ ht₀ t₁ _ (isTrajectoryOn_changeCoordinates_iff.mp hz) (symm_mem_of_mem_image hz₀) t ht
  calc ‖z t - φ x_eq‖ ≤ a * ‖φ.symm (z t) - x_eq‖ := hab _
    _ ≤ a * (k * (b * ‖z t₀ - φ x_eq‖) * Real.exp (-c * (t - t₀))) := by
      gcongr; exact hx.trans (by gcongr; exact hba _)
    _ = a * k * b * ‖z t₀ - φ x_eq‖ * Real.exp (-c * (t - t₀)) := by ring

/-- Global exponential stability with a given rate relative to a set does not depend on the
coordinates: the rate is the same and only the constant changes. -/
@[blueprint "lem:continuousSystem-globallyExponentiallyStableWithRateOn-changeCoordinates-iff"
  (title := "Exponential stability with a given rate in new coordinates, relative to a set")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between Banach
    spaces and
    $s$ a system with no controls on $E$. For a set $C \subseteq E$, $\varphi(x_{\mathrm{eq}})$
    is globally exponentially stable with rate $c$ relative to $\varphi(C)$
    (\cref{def:continuousSystem-globallyExponentiallyStableWithRateOn}) for the system in the
    coordinates $z = \varphi(x)$ (\cref{def:continuousSystem-changeCoordinates}) if and only if
    $x_{\mathrm{eq}}$ is globally exponentially stable with rate $c$ relative to $C$ for $s$.
    The rate is the same in both coordinate systems. -/)
  (proof := /-- Both directions are
    \cref{lem:continuousSystem-globallyExponentiallyStableWithRateOn-changeCoordinates}, for
    $\varphi$ and for $\varphi^{-1}$, with
    \cref{lem:continuousSystem-changeCoordinates-changeCoordinates-symm}. -/)]
theorem globallyExponentiallyStableWithRateOn_changeCoordinates_iff {φ : E ≃ᴬ[ℝ] E'} {c : ℝ} :
    (s.changeCoordinates φ).GloballyExponentiallyStableWithRateOn (φ '' C) (φ x_eq) c ↔
      s.GloballyExponentiallyStableWithRateOn C x_eq c := by
  refine ⟨fun h => ?_, fun h => h.changeCoordinates φ⟩
  have := h.changeCoordinates φ.symm
  rwa [changeCoordinates_changeCoordinates_symm, φ.symm_image_image, φ.symm_apply_apply] at this

/-- Global exponential stability with a given rate does not depend on the coordinates: the rate is
the same and only the constant changes. -/
@[blueprint "lem:continuousSystem-globallyExponentiallyStableWithRate-changeCoordinates-iff"
  (title := "Global exponential stability with a given rate in new coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between Banach
    spaces and
    $s$ a system with no controls on $E$. Then $\varphi(x_{\mathrm{eq}})$ is globally
    exponentially stable with rate $c$
    (\cref{def:continuousSystem-globallyExponentiallyStableWithRate}) for the system in the
    coordinates $z = \varphi(x)$ (\cref{def:continuousSystem-changeCoordinates}) if and only if
    $x_{\mathrm{eq}}$ is globally exponentially stable with rate $c$ for $s$. The rate is the
    same in both coordinate systems. -/)
  (proof := /-- The case $C = E$ of
    \cref{lem:continuousSystem-globallyExponentiallyStableWithRateOn-changeCoordinates-iff}, since
    $\varphi(E)
    = E'$. -/)]
theorem globallyExponentiallyStableWithRate_changeCoordinates_iff {φ : E ≃ᴬ[ℝ] E'} {c : ℝ} :
    (s.changeCoordinates φ).GloballyExponentiallyStableWithRate (φ x_eq) c ↔
      s.GloballyExponentiallyStableWithRate x_eq c := by
  have h :=
    globallyExponentiallyStableWithRateOn_changeCoordinates_iff (s := s) (φ := φ) (C := univ)
      (x_eq := x_eq) (c := c)
  rwa [image_univ_of_surjective φ.surjective] at h

/-- Exponential stability with a given rate carries over to new coordinates. -/
@[blueprint "lem:continuousSystem-globallyExponentiallyStableWithRate-changeCoordinates"
  (title := "Exponential stability with a given rate carries over to new coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between
    Banach spaces and $s$ a system with no controls on $E$. If $x_{\mathrm{eq}}$ is globally
    exponentially stable with rate $c$
    (\cref{def:continuousSystem-globallyExponentiallyStableWithRate}) for $s$, then
    $\varphi(x_{\mathrm{eq}})$ is globally exponentially stable with rate $c$ for the system in
    the coordinates $z = \varphi(x)$ (\cref{def:continuousSystem-changeCoordinates}). -/)
  (proof := /-- One direction of
    \cref{lem:continuousSystem-globallyExponentiallyStableWithRate-changeCoordinates-iff}. -/)]
theorem GloballyExponentiallyStableWithRate.changeCoordinates {c : ℝ}
    (h : s.GloballyExponentiallyStableWithRate x_eq c) (φ : E ≃ᴬ[ℝ] E') :
    (s.changeCoordinates φ).GloballyExponentiallyStableWithRate (φ x_eq) c :=
  globallyExponentiallyStableWithRate_changeCoordinates_iff.mpr h

/-! ### Boundedness -/

variable {x_c : E}

/-- Uniform boundedness carries over to new coordinates, relative to a set. -/
@[blueprint "lem:continuousSystem-uniformlyBoundedOn-changeCoordinates"
  (title := "Uniform boundedness carries over to new coordinates, relative to a set")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between
    Banach spaces and $s$ a system with no controls on $E$. If the trajectories of $s$ are
    uniformly bounded about $x_c$ relative to a set $C \subseteq E$
    (\cref{def:continuousSystem-uniformlyBoundedOn}) for $s$, then the trajectories of the
    system in the coordinates $z = \varphi(x)$ (\cref{def:continuousSystem-changeCoordinates})
    are uniformly bounded about $\varphi(x_c)$ relative to $\varphi(C)$. -/)
  (proof := /-- Trajectories of the two systems correspond
    (\cref{lem:continuousSystem-isTrajectoryOn-changeCoordinates-iff}), and $\varphi$ and
    $\varphi^{-1}$ are Lipschitz, so the distance to $\varphi(x_c)$ and the distance of the
    preimage to $x_c$ bound each other up to constant factors; the constants of the definition
    are rescaled. -/)]
theorem UniformlyBoundedOn.changeCoordinates (h : s.UniformlyBoundedOn C x_c) (φ : E ≃ᴬ[ℝ] E') :
    (s.changeCoordinates φ).UniformlyBoundedOn (φ '' C) (φ x_c) := by
  obtain ⟨a, ha, b, hb, hab, hba⟩ := exists_norm_bounds φ x_c
  obtain ⟨c, hc, hs⟩ := h
  refine ⟨c / b, div_pos hc hb, fun α hα hαc => ?_⟩
  obtain ⟨β, hβ, hs⟩ := hs (b * α) (by positivity) ((lt_div_iff₀' hb).mp hαc)
  refine ⟨a * β, by positivity, fun t₀ ht₀ t₁ z hz hz₀ hzα t ht => (hab _).trans ?_⟩
  gcongr
  exact hs t₀ ht₀ t₁ _ (isTrajectoryOn_changeCoordinates_iff.mp hz) (symm_mem_of_mem_image hz₀)
    ((hba _).trans (by gcongr)) t ht

/-- Uniform boundedness relative to a set does not depend on the coordinates. -/
@[blueprint "lem:continuousSystem-uniformlyBoundedOn-changeCoordinates-iff"
  (title := "Uniform boundedness in new coordinates, relative to a set")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between Banach
    spaces and
    $s$ a system with no controls on $E$. For a set $C \subseteq E$ and a point $x_c \in E$, the
    trajectories of the system in the coordinates $z = \varphi(x)$
    (\cref{def:continuousSystem-changeCoordinates}) are uniformly bounded about $\varphi(x_c)$
    relative to
    $\varphi(C)$ (\cref{def:continuousSystem-uniformlyBoundedOn}) if and only if the
    trajectories of $s$ are uniformly bounded about $x_c$ relative to $C$. -/)
  (proof := /-- Both directions are
    \cref{lem:continuousSystem-uniformlyBoundedOn-changeCoordinates}, for $\varphi$ and for
    $\varphi^{-1}$, with \cref{lem:continuousSystem-changeCoordinates-changeCoordinates-symm}. -/)]
theorem uniformlyBoundedOn_changeCoordinates_iff {φ : E ≃ᴬ[ℝ] E'} :
    (s.changeCoordinates φ).UniformlyBoundedOn (φ '' C) (φ x_c) ↔ s.UniformlyBoundedOn C x_c := by
  refine ⟨fun h => ?_, fun h => h.changeCoordinates φ⟩
  have := h.changeCoordinates φ.symm
  rwa [changeCoordinates_changeCoordinates_symm, φ.symm_image_image, φ.symm_apply_apply] at this

/-- Uniform boundedness does not depend on the coordinates. -/
@[blueprint "lem:continuousSystem-uniformlyBounded-changeCoordinates-iff"
  (title := "Uniform boundedness in new coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between Banach
    spaces and
    $s$ a system with no controls on $E$. For a point $x_c \in E$, the trajectories of the
    system in the coordinates $z = \varphi(x)$ (\cref{def:continuousSystem-changeCoordinates}) are
    uniformly
    bounded about $\varphi(x_c)$ (\cref{def:continuousSystem-uniformlyBounded}) if and only if
    the trajectories of $s$ are uniformly bounded about $x_c$. -/)
  (proof := /-- The case $C = E$ of
    \cref{lem:continuousSystem-uniformlyBoundedOn-changeCoordinates-iff}, since
    $\varphi(E) = E'$. -/)]
theorem uniformlyBounded_changeCoordinates_iff {φ : E ≃ᴬ[ℝ] E'} :
    (s.changeCoordinates φ).UniformlyBounded (φ x_c) ↔ s.UniformlyBounded x_c := by
  have h := uniformlyBoundedOn_changeCoordinates_iff (s := s) (φ := φ) (C := univ) (x_c := x_c)
  rwa [image_univ_of_surjective φ.surjective] at h

/-- Uniform boundedness carries over to new coordinates. -/
@[blueprint "lem:continuousSystem-uniformlyBounded-changeCoordinates"
  (title := "Uniform boundedness carries over to new coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between
    Banach spaces and $s$ a system with no controls on $E$. If the trajectories of $s$ are
    uniformly bounded about $x_c$ (\cref{def:continuousSystem-uniformlyBounded}) for $s$, then
    the trajectories of the system in the coordinates $z = \varphi(x)$
    (\cref{def:continuousSystem-changeCoordinates}) are uniformly bounded about $\varphi(x_c)$. -/)
  (proof := /-- One direction of
    \cref{lem:continuousSystem-uniformlyBounded-changeCoordinates-iff}. -/)]
theorem UniformlyBounded.changeCoordinates (h : s.UniformlyBounded x_c) (φ : E ≃ᴬ[ℝ] E') :
    (s.changeCoordinates φ).UniformlyBounded (φ x_c) :=
  uniformlyBounded_changeCoordinates_iff.mpr h

/-- Global uniform boundedness carries over to new coordinates, relative to a set. -/
@[blueprint "lem:continuousSystem-globallyUniformlyBoundedOn-changeCoordinates"
  (title := "Global uniform boundedness carries over to new coordinates, relative to a set")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between
    Banach spaces and $s$ a system with no controls on $E$. If the trajectories of $s$ are
    globally uniformly bounded about $x_c$ relative to a set $C \subseteq E$
    (\cref{def:continuousSystem-globallyUniformlyBoundedOn}) for $s$, then the trajectories of
    the system in the coordinates $z = \varphi(x)$
    (\cref{def:continuousSystem-changeCoordinates}) are globally uniformly bounded about
    $\varphi(x_c)$ relative to $\varphi(C)$. -/)
  (proof := /-- Trajectories of the two systems correspond
    (\cref{lem:continuousSystem-isTrajectoryOn-changeCoordinates-iff}), and $\varphi$ and
    $\varphi^{-1}$ are Lipschitz, so the distance to $\varphi(x_c)$ and the distance of the
    preimage to $x_c$ bound each other up to constant factors; the constants of the definition
    are rescaled. -/)]
theorem GloballyUniformlyBoundedOn.changeCoordinates (h : s.GloballyUniformlyBoundedOn C x_c)
    (φ : E ≃ᴬ[ℝ] E') :
    (s.changeCoordinates φ).GloballyUniformlyBoundedOn (φ '' C) (φ x_c) := by
  obtain ⟨a, ha, b, hb, hab, hba⟩ := exists_norm_bounds φ x_c
  intro α hα
  obtain ⟨β, hβ, hs⟩ := h (b * α) (by positivity)
  refine ⟨a * β, by positivity, fun t₀ ht₀ t₁ z hz hz₀ hzα t ht => (hab _).trans ?_⟩
  gcongr
  exact hs t₀ ht₀ t₁ _ (isTrajectoryOn_changeCoordinates_iff.mp hz) (symm_mem_of_mem_image hz₀)
    ((hba _).trans (by gcongr)) t ht

/-- Global uniform boundedness relative to a set does not depend on the coordinates. -/
@[blueprint "lem:continuousSystem-globallyUniformlyBoundedOn-changeCoordinates-iff"
  (title := "Global uniform boundedness in new coordinates, relative to a set")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between Banach
    spaces and
    $s$ a system with no controls on $E$. For a set $C \subseteq E$ and a point $x_c \in E$, the
    trajectories of the system in the coordinates $z = \varphi(x)$
    (\cref{def:continuousSystem-changeCoordinates}) are globally uniformly bounded about
    $\varphi(x_c)$
    relative to $\varphi(C)$ (\cref{def:continuousSystem-globallyUniformlyBoundedOn}) if and
    only if the trajectories of $s$ are globally uniformly bounded about $x_c$ relative to $C$. -/)
  (proof := /-- Both directions are
    \cref{lem:continuousSystem-globallyUniformlyBoundedOn-changeCoordinates}, for $\varphi$ and
    for $\varphi^{-1}$, with
    \cref{lem:continuousSystem-changeCoordinates-changeCoordinates-symm}. -/)]
theorem globallyUniformlyBoundedOn_changeCoordinates_iff {φ : E ≃ᴬ[ℝ] E'} :
    (s.changeCoordinates φ).GloballyUniformlyBoundedOn (φ '' C) (φ x_c) ↔
      s.GloballyUniformlyBoundedOn C x_c := by
  refine ⟨fun h => ?_, fun h => h.changeCoordinates φ⟩
  have := h.changeCoordinates φ.symm
  rwa [changeCoordinates_changeCoordinates_symm, φ.symm_image_image, φ.symm_apply_apply] at this

/-- Global uniform boundedness does not depend on the coordinates. -/
@[blueprint "lem:continuousSystem-globallyUniformlyBounded-changeCoordinates-iff"
  (title := "Global uniform boundedness in new coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between Banach
    spaces and
    $s$ a system with no controls on $E$. For a point $x_c \in E$, the trajectories of the
    system in the coordinates $z = \varphi(x)$ (\cref{def:continuousSystem-changeCoordinates}) are
    globally
    uniformly bounded about $\varphi(x_c)$
    (\cref{def:continuousSystem-globallyUniformlyBounded}) if and only if the trajectories of
    $s$ are globally uniformly bounded about $x_c$. -/)
  (proof := /-- The case $C = E$ of
    \cref{lem:continuousSystem-globallyUniformlyBoundedOn-changeCoordinates-iff},
    since
    $\varphi(E) = E'$. -/)]
theorem globallyUniformlyBounded_changeCoordinates_iff {φ : E ≃ᴬ[ℝ] E'} :
    (s.changeCoordinates φ).GloballyUniformlyBounded (φ x_c) ↔ s.GloballyUniformlyBounded x_c := by
  have h :=
    globallyUniformlyBoundedOn_changeCoordinates_iff (s := s) (φ := φ) (C := univ) (x_c := x_c)
  rwa [image_univ_of_surjective φ.surjective] at h

/-- Global uniform boundedness carries over to new coordinates. -/
@[blueprint "lem:continuousSystem-globallyUniformlyBounded-changeCoordinates"
  (title := "Global uniform boundedness carries over to new coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between
    Banach spaces and $s$ a system with no controls on $E$. If the trajectories of $s$ are
    globally uniformly bounded about $x_c$
    (\cref{def:continuousSystem-globallyUniformlyBounded}) for $s$, then the trajectories of the
    system in the coordinates $z = \varphi(x)$ (\cref{def:continuousSystem-changeCoordinates})
    are globally uniformly bounded about $\varphi(x_c)$. -/)
  (proof := /-- One direction of
    \cref{lem:continuousSystem-globallyUniformlyBounded-changeCoordinates-iff}. -/)]
theorem GloballyUniformlyBounded.changeCoordinates (h : s.GloballyUniformlyBounded x_c)
    (φ : E ≃ᴬ[ℝ] E') :
    (s.changeCoordinates φ).GloballyUniformlyBounded (φ x_c) :=
  globallyUniformlyBounded_changeCoordinates_iff.mpr h

end ContinuousSystem
