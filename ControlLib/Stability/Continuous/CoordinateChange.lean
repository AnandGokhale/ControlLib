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
coordinates `z = φ x` (`ContinuousSystem.map`) at `φ x_eq`, relative to `φ '' C`, exactly when it
holds for the original system at `x_eq` relative to `C`.  The map `φ` distorts distances by
bounded factors, so the constants change and the notion does not.

Each result is stated relative to a set, and again for the whole space.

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

/-- One direction of `stableOn_map_iff`. -/
private lemma stableOn_map_of (h : s.StableOn C x_eq) (φ : E ≃ᴬ[ℝ] E') :
    (s.map φ).StableOn (φ '' C) (φ x_eq) := by
  obtain ⟨a, ha, b, hb, hab, hba⟩ := exists_norm_bounds φ x_eq
  intro ε hε t₀ ht₀
  obtain ⟨δ, hδ, hs⟩ := h (ε / a) (div_pos hε ha) t₀ ht₀
  refine ⟨δ / b, div_pos hδ hb, fun t₁ z hz hz₀ hzδ t ht => ?_⟩
  have hx := hs t₁ _ (isTrajectoryOn_map_iff.mp hz) (symm_mem_of_mem_image hz₀)
    ((hba _).trans_lt ((lt_div_iff₀' hb).mp hzδ)) t ht
  exact (hab _).trans_lt ((lt_div_iff₀' ha).mp hx)

/-- Stability relative to a set does not depend on the coordinates. -/
@[blueprint "lem:continuousSystem-stableOn-map-iff"
  (title := "Stability in new coordinates, relative to a set")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between Banach
    spaces and
    $s$ a system with no controls on $E$. For a set $C \subseteq E$, $\varphi(x_{\mathrm{eq}})$
    is stable relative to $\varphi(C)$ (\cref{def:continuousSystem-stableOn}) for the system in
    the coordinates $z = \varphi(x)$ (\cref{def:continuousSystem-map}) if and only if
    $x_{\mathrm{eq}}$ is stable relative to $C$ for $s$. -/)
  (proof := /-- Trajectories of the two systems correspond
    (\cref{lem:continuousSystem-isTrajectoryOn-map-iff}), and $\varphi$ and $\varphi^{-1}$ are
    Lipschitz, so the distance to $\varphi(x_{\mathrm{eq}})$ and the distance of the preimage to
    $x_{\mathrm{eq}}$ bound each other up to constant factors; the constants of the definition
    are rescaled. The converse is the same statement for $\varphi^{-1}$
    (\cref{lem:continuousSystem-map-map-symm}). -/)]
theorem stableOn_map_iff {φ : E ≃ᴬ[ℝ] E'} :
    (s.map φ).StableOn (φ '' C) (φ x_eq) ↔ s.StableOn C x_eq := by
  refine ⟨fun h => ?_, fun h => stableOn_map_of h φ⟩
  have := stableOn_map_of h φ.symm
  rwa [map_map_symm, φ.symm_image_image, φ.symm_apply_apply] at this

/-- Stability does not depend on the coordinates. -/
@[blueprint "lem:continuousSystem-stable-map-iff"
  (title := "Stability in new coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between Banach
    spaces and
    $s$ a system with no controls on $E$. Then $\varphi(x_{\mathrm{eq}})$ is stable
    (\cref{def:continuousSystem-stable}) for the system in the coordinates $z = \varphi(x)$
    (\cref{def:continuousSystem-map}) if and only if $x_{\mathrm{eq}}$ is stable for $s$. -/)
  (proof := /-- The case $C = E$ of \cref{lem:continuousSystem-stableOn-map-iff}, since $\varphi(E)
    = E'$. -/)]
theorem stable_map_iff {φ : E ≃ᴬ[ℝ] E'} :
    (s.map φ).Stable (φ x_eq) ↔ s.Stable x_eq := by
  have h := stableOn_map_iff (s := s) (φ := φ) (C := univ) (x_eq := x_eq)
  rwa [image_univ_of_surjective φ.surjective] at h

/-- Instability relative to a set does not depend on the coordinates. -/
@[blueprint "lem:continuousSystem-unstableOn-map-iff"
  (title := "Instability in new coordinates, relative to a set")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between Banach
    spaces and
    $s$ a system with no controls on $E$. For a set $C \subseteq E$, $\varphi(x_{\mathrm{eq}})$
    is unstable relative to $\varphi(C)$ (\cref{def:continuousSystem-unstableOn}) for the system
    in the coordinates $z = \varphi(x)$ (\cref{def:continuousSystem-map}) if and only if
    $x_{\mathrm{eq}}$ is unstable relative to $C$ for $s$. -/)
  (proof := /-- Instability is the negation of stability, so this is
    \cref{lem:continuousSystem-stableOn-map-iff}. -/)]
theorem unstableOn_map_iff {φ : E ≃ᴬ[ℝ] E'} :
    (s.map φ).UnstableOn (φ '' C) (φ x_eq) ↔ s.UnstableOn C x_eq :=
  not_congr stableOn_map_iff

/-- Instability does not depend on the coordinates. -/
@[blueprint "lem:continuousSystem-unstable-map-iff"
  (title := "Instability in new coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between Banach
    spaces and
    $s$ a system with no controls on $E$. Then $\varphi(x_{\mathrm{eq}})$ is unstable
    (\cref{def:continuousSystem-unstable}) for the system in the coordinates $z = \varphi(x)$
    (\cref{def:continuousSystem-map}) if and only if $x_{\mathrm{eq}}$ is unstable for $s$. -/)
  (proof := /-- Instability is the negation of stability, so this is
    \cref{lem:continuousSystem-stable-map-iff}. -/)]
theorem unstable_map_iff {φ : E ≃ᴬ[ℝ] E'} :
    (s.map φ).Unstable (φ x_eq) ↔ s.Unstable x_eq :=
  not_congr stable_map_iff

/-- One direction of `uniformlyStableOn_map_iff`. -/
private lemma uniformlyStableOn_map_of (h : s.UniformlyStableOn C x_eq) (φ : E ≃ᴬ[ℝ] E') :
    (s.map φ).UniformlyStableOn (φ '' C) (φ x_eq) := by
  obtain ⟨a, ha, b, hb, hab, hba⟩ := exists_norm_bounds φ x_eq
  intro ε hε
  obtain ⟨δ, hδ, hs⟩ := h (ε / a) (div_pos hε ha)
  refine ⟨δ / b, div_pos hδ hb, fun t₀ ht₀ t₁ z hz hz₀ hzδ t ht => ?_⟩
  have hx := hs t₀ ht₀ t₁ _ (isTrajectoryOn_map_iff.mp hz) (symm_mem_of_mem_image hz₀)
    ((hba _).trans_lt ((lt_div_iff₀' hb).mp hzδ)) t ht
  exact (hab _).trans_lt ((lt_div_iff₀' ha).mp hx)

/-- Uniform stability relative to a set does not depend on the coordinates. -/
@[blueprint "lem:continuousSystem-uniformlyStableOn-map-iff"
  (title := "Uniform stability in new coordinates, relative to a set")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between Banach
    spaces and
    $s$ a system with no controls on $E$. For a set $C \subseteq E$, $\varphi(x_{\mathrm{eq}})$
    is uniformly stable relative to $\varphi(C)$ (\cref{def:continuousSystem-uniformlyStableOn})
    for the system in the coordinates $z = \varphi(x)$ (\cref{def:continuousSystem-map}) if and
    only if $x_{\mathrm{eq}}$ is uniformly stable relative to $C$ for $s$. -/)
  (proof := /-- Trajectories of the two systems correspond
    (\cref{lem:continuousSystem-isTrajectoryOn-map-iff}), and $\varphi$ and $\varphi^{-1}$ are
    Lipschitz, so the distance to $\varphi(x_{\mathrm{eq}})$ and the distance of the preimage to
    $x_{\mathrm{eq}}$ bound each other up to constant factors; the constants of the definition
    are rescaled. The converse is the same statement for $\varphi^{-1}$
    (\cref{lem:continuousSystem-map-map-symm}). -/)]
theorem uniformlyStableOn_map_iff {φ : E ≃ᴬ[ℝ] E'} :
    (s.map φ).UniformlyStableOn (φ '' C) (φ x_eq) ↔ s.UniformlyStableOn C x_eq := by
  refine ⟨fun h => ?_, fun h => uniformlyStableOn_map_of h φ⟩
  have := uniformlyStableOn_map_of h φ.symm
  rwa [map_map_symm, φ.symm_image_image, φ.symm_apply_apply] at this

/-- Uniform stability does not depend on the coordinates. -/
@[blueprint "lem:continuousSystem-uniformlyStable-map-iff"
  (title := "Uniform stability in new coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between Banach
    spaces and
    $s$ a system with no controls on $E$. Then $\varphi(x_{\mathrm{eq}})$ is uniformly stable
    (\cref{def:continuousSystem-uniformlyStable}) for the system in the coordinates $z =
    \varphi(x)$ (\cref{def:continuousSystem-map}) if and only if $x_{\mathrm{eq}}$ is uniformly
    stable for $s$. -/)
  (proof := /-- The case $C = E$ of \cref{lem:continuousSystem-uniformlyStableOn-map-iff}, since
    $\varphi(E)
    = E'$. -/)]
theorem uniformlyStable_map_iff {φ : E ≃ᴬ[ℝ] E'} :
    (s.map φ).UniformlyStable (φ x_eq) ↔ s.UniformlyStable x_eq := by
  have h := uniformlyStableOn_map_iff (s := s) (φ := φ) (C := univ) (x_eq := x_eq)
  rwa [image_univ_of_surjective φ.surjective] at h

/-- One direction of `globallyUniformlyStableOn_map_iff`. -/
private lemma globallyUniformlyStableOn_map_of (h : s.GloballyUniformlyStableOn C x_eq)
    (φ : E ≃ᴬ[ℝ] E') :
    (s.map φ).GloballyUniformlyStableOn (φ '' C) (φ x_eq) := by
  obtain ⟨a, ha, b, hb, hab, hba⟩ := exists_norm_bounds φ x_eq
  obtain ⟨δ, hδ, hδt, hs⟩ := h
  refine ⟨fun ε => δ (ε / a) / b, fun ε hε => div_pos (hδ _ (div_pos hε ha)) hb,
    (hδt.comp (tendsto_id.atTop_div_const ha)).atTop_div_const hb,
    fun ε hε t₀ ht₀ t₁ z hz hz₀ hzδ t ht => ?_⟩
  have hx := hs (ε / a) (div_pos hε ha) t₀ ht₀ t₁ _ (isTrajectoryOn_map_iff.mp hz)
    (symm_mem_of_mem_image hz₀) ((hba _).trans_lt ((lt_div_iff₀' hb).mp hzδ)) t ht
  exact (hab _).trans_lt ((lt_div_iff₀' ha).mp hx)

/-- Global uniform stability relative to a set does not depend on the coordinates. -/
@[blueprint "lem:continuousSystem-globallyUniformlyStableOn-map-iff"
  (title := "Global uniform stability in new coordinates, relative to a set")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between Banach
    spaces and
    $s$ a system with no controls on $E$. For a set $C \subseteq E$, $\varphi(x_{\mathrm{eq}})$
    is globally uniformly stable relative to $\varphi(C)$
    (\cref{def:continuousSystem-globallyUniformlyStableOn}) for the system in the coordinates $z
    = \varphi(x)$ (\cref{def:continuousSystem-map}) if and only if $x_{\mathrm{eq}}$ is globally
    uniformly stable relative to $C$ for $s$. -/)
  (proof := /-- Trajectories of the two systems correspond
    (\cref{lem:continuousSystem-isTrajectoryOn-map-iff}), and $\varphi$ and $\varphi^{-1}$ are
    Lipschitz, so the distance to $\varphi(x_{\mathrm{eq}})$ and the distance of the preimage to
    $x_{\mathrm{eq}}$ bound each other up to constant factors; the constants of the definition
    are rescaled. The converse is the same statement for $\varphi^{-1}$
    (\cref{lem:continuousSystem-map-map-symm}). -/)]
theorem globallyUniformlyStableOn_map_iff {φ : E ≃ᴬ[ℝ] E'} :
    (s.map φ).GloballyUniformlyStableOn (φ '' C) (φ x_eq) ↔ s.GloballyUniformlyStableOn C x_eq := by
  refine ⟨fun h => ?_, fun h => globallyUniformlyStableOn_map_of h φ⟩
  have := globallyUniformlyStableOn_map_of h φ.symm
  rwa [map_map_symm, φ.symm_image_image, φ.symm_apply_apply] at this

/-- Global uniform stability does not depend on the coordinates. -/
@[blueprint "lem:continuousSystem-globallyUniformlyStable-map-iff"
  (title := "Global uniform stability in new coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between Banach
    spaces and
    $s$ a system with no controls on $E$. Then $\varphi(x_{\mathrm{eq}})$ is globally uniformly
    stable (\cref{def:continuousSystem-globallyUniformlyStable}) for the system in the
    coordinates $z = \varphi(x)$ (\cref{def:continuousSystem-map}) if and only if
    $x_{\mathrm{eq}}$ is globally uniformly stable for $s$. -/)
  (proof := /-- The case $C = E$ of \cref{lem:continuousSystem-globallyUniformlyStableOn-map-iff},
    since
    $\varphi(E) = E'$. -/)]
theorem globallyUniformlyStable_map_iff {φ : E ≃ᴬ[ℝ] E'} :
    (s.map φ).GloballyUniformlyStable (φ x_eq) ↔ s.GloballyUniformlyStable x_eq := by
  have h := globallyUniformlyStableOn_map_iff (s := s) (φ := φ) (C := univ) (x_eq := x_eq)
  rwa [image_univ_of_surjective φ.surjective] at h

/-! ### Asymptotic stability -/

/-- One direction of `locallyAsymptoticallyStableOn_map_iff`. -/
private lemma locallyAsymptoticallyStableOn_map_of (h : s.LocallyAsymptoticallyStableOn C x_eq)
    (φ : E ≃ᴬ[ℝ] E') :
    (s.map φ).LocallyAsymptoticallyStableOn (φ '' C) (φ x_eq) := by
  obtain ⟨a, ha, b, hb, hab, hba⟩ := exists_norm_bounds φ x_eq
  refine ⟨stableOn_map_of h.1 φ, fun t₀ ht₀ => ?_⟩
  obtain ⟨c, hc, hfc, hconv⟩ := h.2 t₀ ht₀
  refine ⟨c / b, div_pos hc hb, fun t₁ z ht hz hz₀ => ?_, fun z hz hz₀ hzc => ?_⟩
  · refine isForwardCompleteOn_map_iff.mpr hfc t₁ z ht hz
      ⟨φ.symm (z t₀), ⟨?_, symm_mem_of_mem_image hz₀.2⟩, φ.apply_symm_apply _⟩
    have hz₀' := hz₀.1
    rw [Metric.mem_ball, dist_eq_norm] at hz₀' ⊢
    exact (hba _).trans_lt ((lt_div_iff₀' hb).mp hz₀')
  · exact tendsto_of_tendsto_symm (hconv _ (isTrajectoryOn_map_iff.mp hz)
      (symm_mem_of_mem_image hz₀) ((hba _).trans_lt ((lt_div_iff₀' hb).mp hzc)))

/-- Local asymptotic stability relative to a set does not depend on the coordinates. -/
@[blueprint "lem:continuousSystem-locallyAsymptoticallyStableOn-map-iff"
  (title := "Local asymptotic stability in new coordinates, relative to a set")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between Banach
    spaces and
    $s$ a system with no controls on $E$. For a set $C \subseteq E$, $\varphi(x_{\mathrm{eq}})$
    is locally asymptotically stable relative to $\varphi(C)$
    (\cref{def:continuousSystem-locallyAsymptoticallyStableOn}) for the system in the
    coordinates $z = \varphi(x)$ (\cref{def:continuousSystem-map}) if and only if
    $x_{\mathrm{eq}}$ is locally asymptotically stable relative to $C$ for $s$. -/)
  (proof := /-- Trajectories of the two systems correspond
    (\cref{lem:continuousSystem-isTrajectoryOn-map-iff}), and $\varphi$ and $\varphi^{-1}$ are
    Lipschitz, so the distance to $\varphi(x_{\mathrm{eq}})$ and the distance of the preimage to
    $x_{\mathrm{eq}}$ bound each other up to constant factors; the constants of the definition
    are rescaled. The converse is the same statement for $\varphi^{-1}$
    (\cref{lem:continuousSystem-map-map-symm}). Forward completeness transfers by
    \cref{lem:continuousSystem-isForwardCompleteOn-map-iff}, and convergence because $\varphi$
    is continuous. -/)]
theorem locallyAsymptoticallyStableOn_map_iff {φ : E ≃ᴬ[ℝ] E'} :
    (s.map φ).LocallyAsymptoticallyStableOn (φ '' C) (φ x_eq) ↔
      s.LocallyAsymptoticallyStableOn C x_eq := by
  refine ⟨fun h => ?_, fun h => locallyAsymptoticallyStableOn_map_of h φ⟩
  have := locallyAsymptoticallyStableOn_map_of h φ.symm
  rwa [map_map_symm, φ.symm_image_image, φ.symm_apply_apply] at this

/-- Local asymptotic stability does not depend on the coordinates. -/
@[blueprint "lem:continuousSystem-locallyAsymptoticallyStable-map-iff"
  (title := "Local asymptotic stability in new coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between Banach
    spaces and
    $s$ a system with no controls on $E$. Then $\varphi(x_{\mathrm{eq}})$ is locally
    asymptotically stable (\cref{def:continuousSystem-locallyAsymptoticallyStable}) for the
    system in the coordinates $z = \varphi(x)$ (\cref{def:continuousSystem-map}) if and only if
    $x_{\mathrm{eq}}$ is locally asymptotically stable for $s$. -/)
  (proof := /-- The case $C = E$ of
    \cref{lem:continuousSystem-locallyAsymptoticallyStableOn-map-iff}, since
    $\varphi(E) = E'$. -/)]
theorem locallyAsymptoticallyStable_map_iff {φ : E ≃ᴬ[ℝ] E'} :
    (s.map φ).LocallyAsymptoticallyStable (φ x_eq) ↔ s.LocallyAsymptoticallyStable x_eq := by
  have h := locallyAsymptoticallyStableOn_map_iff (s := s) (φ := φ) (C := univ) (x_eq := x_eq)
  rwa [image_univ_of_surjective φ.surjective] at h

/-- One direction of `globallyAsymptoticallyStableOn_map_iff`. -/
private lemma globallyAsymptoticallyStableOn_map_of (h : s.GloballyAsymptoticallyStableOn C x_eq)
    (φ : E ≃ᴬ[ℝ] E') :
    (s.map φ).GloballyAsymptoticallyStableOn (φ '' C) (φ x_eq) := by
  refine ⟨stableOn_map_of h.1 φ, fun t₀ ht₀ => ?_⟩
  obtain ⟨hfc, hconv⟩ := h.2 t₀ ht₀
  exact ⟨isForwardCompleteOn_map_iff.mpr hfc, fun z hz hz₀ => tendsto_of_tendsto_symm
    (hconv _ (isTrajectoryOn_map_iff.mp hz) (symm_mem_of_mem_image hz₀))⟩

/-- Global asymptotic stability relative to a set does not depend on the coordinates. -/
@[blueprint "lem:continuousSystem-globallyAsymptoticallyStableOn-map-iff"
  (title := "Global asymptotic stability in new coordinates, relative to a set")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between Banach
    spaces and
    $s$ a system with no controls on $E$. For a set $C \subseteq E$, $\varphi(x_{\mathrm{eq}})$
    is globally asymptotically stable relative to $\varphi(C)$
    (\cref{def:continuousSystem-globallyAsymptoticallyStableOn}) for the system in the
    coordinates $z = \varphi(x)$ (\cref{def:continuousSystem-map}) if and only if
    $x_{\mathrm{eq}}$ is globally asymptotically stable relative to $C$ for $s$. -/)
  (proof := /-- Stability transfers by \cref{lem:continuousSystem-stableOn-map-iff}, forward
    completeness by
    \cref{lem:continuousSystem-isForwardCompleteOn-map-iff}, and convergence because
    trajectories correspond (\cref{lem:continuousSystem-isTrajectoryOn-map-iff}) and $\varphi$
    is continuous. The converse is the same statement for $\varphi^{-1}$
    (\cref{lem:continuousSystem-map-map-symm}). -/)]
theorem globallyAsymptoticallyStableOn_map_iff {φ : E ≃ᴬ[ℝ] E'} :
    (s.map φ).GloballyAsymptoticallyStableOn (φ '' C) (φ x_eq) ↔
      s.GloballyAsymptoticallyStableOn C x_eq := by
  refine ⟨fun h => ?_, fun h => globallyAsymptoticallyStableOn_map_of h φ⟩
  have := globallyAsymptoticallyStableOn_map_of h φ.symm
  rwa [map_map_symm, φ.symm_image_image, φ.symm_apply_apply] at this

/-- Global asymptotic stability does not depend on the coordinates. -/
@[blueprint "lem:continuousSystem-globallyAsymptoticallyStable-map-iff"
  (title := "Global asymptotic stability in new coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between Banach
    spaces and
    $s$ a system with no controls on $E$. Then $\varphi(x_{\mathrm{eq}})$ is globally
    asymptotically stable (\cref{def:continuousSystem-globallyAsymptoticallyStable}) for the
    system in the coordinates $z = \varphi(x)$ (\cref{def:continuousSystem-map}) if and only if
    $x_{\mathrm{eq}}$ is globally asymptotically stable for $s$. -/)
  (proof := /-- The case $C = E$ of
    \cref{lem:continuousSystem-globallyAsymptoticallyStableOn-map-iff},
    since $\varphi(E) = E'$. -/)]
theorem globallyAsymptoticallyStable_map_iff {φ : E ≃ᴬ[ℝ] E'} :
    (s.map φ).GloballyAsymptoticallyStable (φ x_eq) ↔ s.GloballyAsymptoticallyStable x_eq := by
  have h := globallyAsymptoticallyStableOn_map_iff (s := s) (φ := φ) (C := univ) (x_eq := x_eq)
  rwa [image_univ_of_surjective φ.surjective] at h

/-- One inclusion of `regionOfAttractionWithin_map`. -/
private lemma mem_regionOfAttractionWithin_map_of {D : Set E} {x₀ : E}
    (h : x₀ ∈ s.regionOfAttractionWithin D C x_eq) (φ : E ≃ᴬ[ℝ] E') :
    φ x₀ ∈ (s.map φ).regionOfAttractionWithin (φ '' D) (φ '' C) (φ x_eq) := by
  have hD : ∀ {I : Set ℝ} {z : ℝ → E'}, MapsTo z I (φ '' D) →
      MapsTo (fun τ => φ.symm (z τ)) I D := fun hz τ hτ => symm_mem_of_mem_image (hz hτ)
  refine ⟨mem_image_of_mem φ h.1, fun t₀ ht₀ => ⟨fun t₁ z ht hz hz₀ hzD => ?_,
    fun z hz hz₀ hzD => ?_⟩⟩
  · obtain ⟨y, hy, hyD, hyx⟩ := (h.2 t₀ ht₀).1 t₁ _ ht (isTrajectoryOn_map_iff.mp hz)
      (by simp only [hz₀, φ.symm_apply_apply]) (hD hzD)
    refine ⟨fun t => φ (y t), hy.map φ, fun t ht => mem_image_of_mem φ (hyD ht), fun t ht => ?_⟩
    simp only [hyx ht, φ.apply_symm_apply]
  · exact tendsto_of_tendsto_symm ((h.2 t₀ ht₀).2 _ (isTrajectoryOn_map_iff.mp hz)
      (by simp only [hz₀, φ.symm_apply_apply]) (hD hzD))

/-- The region of attraction within a set, in new coordinates, is the image of the region of
attraction. -/
@[blueprint "lem:continuousSystem-regionOfAttractionWithin-map"
  (title := "The region of attraction within a set, in new coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between Banach
    spaces and
    $s$ a system with no controls on $E$. For sets $D, C \subseteq E$, the region of attraction
    of $\varphi(x_{\mathrm{eq}})$ within $\varphi(D)$ relative to $\varphi(C)$
    (\cref{def:continuousSystem-regionOfAttractionWithin}) for the system in the coordinates $z
    = \varphi(x)$ (\cref{def:continuousSystem-map}) is the image under $\varphi$ of the region
    of attraction of $x_{\mathrm{eq}}$ within $D$ relative to $C$ for $s$. -/)
  (proof := /-- Trajectories of the two systems correspond
    (\cref{lem:continuousSystem-isTrajectoryOn-map-iff}), they stay in $\varphi(D)$ exactly when
    their preimages stay in $D$, and $\varphi$ is continuous. This gives one inclusion; the
    other is the same inclusion for $\varphi^{-1}$ (\cref{lem:continuousSystem-map-map-symm}). -/)]
theorem regionOfAttractionWithin_map {φ : E ≃ᴬ[ℝ] E'} {D : Set E} :
    (s.map φ).regionOfAttractionWithin (φ '' D) (φ '' C) (φ x_eq) =
      φ '' s.regionOfAttractionWithin D C x_eq := by
  refine Subset.antisymm (fun z hz => ?_) (image_subset_iff.mpr fun x hx =>
    mem_regionOfAttractionWithin_map_of hx φ)
  have := mem_regionOfAttractionWithin_map_of hz φ.symm
  rw [map_map_symm, φ.symm_image_image, φ.symm_image_image, φ.symm_apply_apply] at this
  exact ⟨φ.symm z, this, φ.apply_symm_apply z⟩

/-- The region of attraction in new coordinates is the image of the region of attraction. -/
@[blueprint "lem:continuousSystem-regionOfAttraction-map"
  (title := "The region of attraction in new coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between Banach
    spaces and
    $s$ a system with no controls on $E$. For a set $C \subseteq E$, the region of attraction of
    $\varphi(x_{\mathrm{eq}})$ relative to $\varphi(C)$
    (\cref{def:continuousSystem-regionOfAttraction}) for the system in the coordinates $z =
    \varphi(x)$ (\cref{def:continuousSystem-map}) is the image under $\varphi$ of the region of
    attraction of $x_{\mathrm{eq}}$ relative to $C$ for $s$. -/)
  (proof := /-- The case $D = E$ of \cref{lem:continuousSystem-regionOfAttractionWithin-map}, since
    $\varphi(E) = E'$. -/)]
theorem regionOfAttraction_map {φ : E ≃ᴬ[ℝ] E'} :
    (s.map φ).regionOfAttraction (φ '' C) (φ x_eq) = φ '' s.regionOfAttraction C x_eq := by
  have h := regionOfAttractionWithin_map (s := s) (φ := φ) (C := C) (x_eq := x_eq) (D := univ)
  rwa [image_univ_of_surjective φ.surjective] at h

/-- A convergence time that is uniform from a ball gives one in new coordinates, from a ball whose
radius is smaller by a fixed factor. -/
private lemma exists_hasUniformConvergenceTimeOn_map_of (φ : E ≃ᴬ[ℝ] E') (C : Set E) (x_eq : E) :
    ∃ b > (0 : ℝ), ∀ {s : ContinuousSystem E Unit} {c : ℝ},
      s.HasUniformConvergenceTimeOn C x_eq c →
      (s.map φ).HasUniformConvergenceTimeOn (φ '' C) (φ x_eq) (c / b) := by
  obtain ⟨a, ha, b, hb, hab, hba⟩ := exists_norm_bounds φ x_eq
  refine ⟨b, hb, fun {s c} h η hη => ?_⟩
  obtain ⟨T, hT, hs⟩ := h (η / a) (div_pos hη ha)
  refine ⟨T, hT, fun t₀ ht₀ t₁ z hz hz₀ hzc t ht => ?_⟩
  have hx := hs t₀ ht₀ t₁ _ (isTrajectoryOn_map_iff.mp hz) (symm_mem_of_mem_image hz₀)
    ((hba _).trans_lt ((lt_div_iff₀' hb).mp hzc)) t ht
  exact (hab _).trans_lt ((lt_div_iff₀' ha).mp hx)

/-- One direction of `uniformlyAsymptoticallyStableOn_map_iff`. -/
private lemma uniformlyAsymptoticallyStableOn_map_of (h : s.UniformlyAsymptoticallyStableOn C x_eq)
    (φ : E ≃ᴬ[ℝ] E') :
    (s.map φ).UniformlyAsymptoticallyStableOn (φ '' C) (φ x_eq) := by
  obtain ⟨b, hb, hT⟩ := exists_hasUniformConvergenceTimeOn_map_of φ C x_eq
  obtain ⟨c, hc, hct⟩ := h.2
  exact ⟨uniformlyStableOn_map_of h.1 φ, c / b, div_pos hc hb, hT hct⟩

/-- Uniform asymptotic stability relative to a set does not depend on the coordinates. -/
@[blueprint "lem:continuousSystem-uniformlyAsymptoticallyStableOn-map-iff"
  (title := "Uniform asymptotic stability in new coordinates, relative to a set")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between Banach
    spaces and
    $s$ a system with no controls on $E$. For a set $C \subseteq E$, $\varphi(x_{\mathrm{eq}})$
    is uniformly asymptotically stable relative to $\varphi(C)$
    (\cref{def:continuousSystem-uniformlyAsymptoticallyStableOn}) for the system in the
    coordinates $z = \varphi(x)$ (\cref{def:continuousSystem-map}) if and only if
    $x_{\mathrm{eq}}$ is uniformly asymptotically stable relative to $C$ for $s$. -/)
  (proof := /-- Uniform stability transfers by
    \cref{lem:continuousSystem-uniformlyStableOn-map-iff}. A
    uniform convergence time from a ball of radius $c$ gives one in the new coordinates from a
    ball of radius $c / b$, with $b$ a Lipschitz constant of $\varphi^{-1}$. The converse is the
    same statement for $\varphi^{-1}$ (\cref{lem:continuousSystem-map-map-symm}). -/)]
theorem uniformlyAsymptoticallyStableOn_map_iff {φ : E ≃ᴬ[ℝ] E'} :
    (s.map φ).UniformlyAsymptoticallyStableOn (φ '' C) (φ x_eq) ↔
      s.UniformlyAsymptoticallyStableOn C x_eq := by
  refine ⟨fun h => ?_, fun h => uniformlyAsymptoticallyStableOn_map_of h φ⟩
  have := uniformlyAsymptoticallyStableOn_map_of h φ.symm
  rwa [map_map_symm, φ.symm_image_image, φ.symm_apply_apply] at this

/-- Uniform asymptotic stability does not depend on the coordinates. -/
@[blueprint "lem:continuousSystem-uniformlyAsymptoticallyStable-map-iff"
  (title := "Uniform asymptotic stability in new coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between Banach
    spaces and
    $s$ a system with no controls on $E$. Then $\varphi(x_{\mathrm{eq}})$ is uniformly
    asymptotically stable (\cref{def:continuousSystem-uniformlyAsymptoticallyStable}) for the
    system in the coordinates $z = \varphi(x)$ (\cref{def:continuousSystem-map}) if and only if
    $x_{\mathrm{eq}}$ is uniformly asymptotically stable for $s$. -/)
  (proof := /-- The case $C = E$ of
    \cref{lem:continuousSystem-uniformlyAsymptoticallyStableOn-map-iff},
    since $\varphi(E) = E'$. -/)]
theorem uniformlyAsymptoticallyStable_map_iff {φ : E ≃ᴬ[ℝ] E'} :
    (s.map φ).UniformlyAsymptoticallyStable (φ x_eq) ↔ s.UniformlyAsymptoticallyStable x_eq := by
  have h := uniformlyAsymptoticallyStableOn_map_iff (s := s) (φ := φ) (C := univ) (x_eq := x_eq)
  rwa [image_univ_of_surjective φ.surjective] at h

/-- One direction of `globallyUniformlyAsymptoticallyStableOn_map_iff`. -/
private lemma globallyUniformlyAsymptoticallyStableOn_map_of
    (h : s.GloballyUniformlyAsymptoticallyStableOn C x_eq)
    (φ : E ≃ᴬ[ℝ] E') :
    (s.map φ).GloballyUniformlyAsymptoticallyStableOn (φ '' C) (φ x_eq) := by
  obtain ⟨b, hb, hT⟩ := exists_hasUniformConvergenceTimeOn_map_of φ C x_eq
  refine ⟨globallyUniformlyStableOn_map_of h.1 φ, fun c hc => ?_⟩
  have := hT (h.2 (c * b) (by positivity))
  rwa [mul_div_cancel_right₀ c hb.ne'] at this

/-- Global uniform asymptotic stability relative to a set does not depend on the coordinates. -/
@[blueprint "lem:continuousSystem-globallyUniformlyAsymptoticallyStableOn-map-iff"
  (title := "Global uniform asymptotic stability in new coordinates, relative to a set")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between Banach
    spaces and
    $s$ a system with no controls on $E$. For a set $C \subseteq E$, $\varphi(x_{\mathrm{eq}})$
    is globally uniformly asymptotically stable relative to $\varphi(C)$
    (\cref{def:continuousSystem-globallyUniformlyAsymptoticallyStableOn}) for the system in the
    coordinates $z = \varphi(x)$ (\cref{def:continuousSystem-map}) if and only if
    $x_{\mathrm{eq}}$ is globally uniformly asymptotically stable relative to $C$ for $s$. -/)
  (proof := /-- Global uniform stability transfers by
    \cref{lem:continuousSystem-globallyUniformlyStableOn-map-iff}. A uniform convergence time
    from the ball of radius $c b$ gives one in the new coordinates from the ball of radius $c$,
    with $b$ a Lipschitz constant of $\varphi^{-1}$. The converse is the same statement for
    $\varphi^{-1}$ (\cref{lem:continuousSystem-map-map-symm}). -/)]
theorem globallyUniformlyAsymptoticallyStableOn_map_iff {φ : E ≃ᴬ[ℝ] E'} :
    (s.map φ).GloballyUniformlyAsymptoticallyStableOn (φ '' C) (φ x_eq) ↔
      s.GloballyUniformlyAsymptoticallyStableOn C x_eq := by
  refine ⟨fun h => ?_, fun h => globallyUniformlyAsymptoticallyStableOn_map_of h φ⟩
  have := globallyUniformlyAsymptoticallyStableOn_map_of h φ.symm
  rwa [map_map_symm, φ.symm_image_image, φ.symm_apply_apply] at this

/-- Global uniform asymptotic stability does not depend on the coordinates. -/
@[blueprint "lem:continuousSystem-globallyUniformlyAsymptoticallyStable-map-iff"
  (title := "Global uniform asymptotic stability in new coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between Banach
    spaces and
    $s$ a system with no controls on $E$. Then $\varphi(x_{\mathrm{eq}})$ is globally uniformly
    asymptotically stable (\cref{def:continuousSystem-globallyUniformlyAsymptoticallyStable})
    for the system in the coordinates $z = \varphi(x)$ (\cref{def:continuousSystem-map}) if and
    only if $x_{\mathrm{eq}}$ is globally uniformly asymptotically stable for $s$. -/)
  (proof := /-- The case $C = E$ of
    \cref{lem:continuousSystem-globallyUniformlyAsymptoticallyStableOn-map-iff}, since
    $\varphi(E) = E'$. -/)]
theorem globallyUniformlyAsymptoticallyStable_map_iff {φ : E ≃ᴬ[ℝ] E'} :
    (s.map φ).GloballyUniformlyAsymptoticallyStable (φ x_eq) ↔
      s.GloballyUniformlyAsymptoticallyStable x_eq := by
  have h :=
    globallyUniformlyAsymptoticallyStableOn_map_iff (s := s) (φ := φ) (C := univ) (x_eq := x_eq)
  rwa [image_univ_of_surjective φ.surjective] at h

/-! ### Exponential stability -/

/-- One direction of `locallyExponentiallyStableOn_map_iff`. -/
private lemma locallyExponentiallyStableOn_map_of (h : s.LocallyExponentiallyStableOn C x_eq)
    (φ : E ≃ᴬ[ℝ] E') :
    (s.map φ).LocallyExponentiallyStableOn (φ '' C) (φ x_eq) := by
  obtain ⟨a, ha, b, hb, hab, hba⟩ := exists_norm_bounds φ x_eq
  obtain ⟨c, hc, k, hk, γ, hγ, hs⟩ := h
  refine ⟨c / b, div_pos hc hb, a * k * b, by positivity, γ, hγ,
    fun t₀ ht₀ t₁ z hz hz₀ hzc t ht => ?_⟩
  have hx := hs t₀ ht₀ t₁ _ (isTrajectoryOn_map_iff.mp hz) (symm_mem_of_mem_image hz₀)
    ((hba _).trans_lt ((lt_div_iff₀' hb).mp hzc)) t ht
  calc ‖z t - φ x_eq‖ ≤ a * ‖φ.symm (z t) - x_eq‖ := hab _
    _ ≤ a * (k * (b * ‖z t₀ - φ x_eq‖) * Real.exp (-γ * (t - t₀))) := by
      gcongr; exact hx.trans (by gcongr; exact hba _)
    _ = a * k * b * ‖z t₀ - φ x_eq‖ * Real.exp (-γ * (t - t₀)) := by ring

/-- Local exponential stability relative to a set does not depend on the coordinates. -/
@[blueprint "lem:continuousSystem-locallyExponentiallyStableOn-map-iff"
  (title := "Local exponential stability in new coordinates, relative to a set")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between Banach
    spaces and
    $s$ a system with no controls on $E$. For a set $C \subseteq E$, $\varphi(x_{\mathrm{eq}})$
    is locally exponentially stable relative to $\varphi(C)$
    (\cref{def:continuousSystem-locallyExponentiallyStableOn}) for the system in the coordinates
    $z = \varphi(x)$ (\cref{def:continuousSystem-map}) if and only if $x_{\mathrm{eq}}$ is
    locally exponentially stable relative to $C$ for $s$. -/)
  (proof := /-- Trajectories of the two systems correspond
    (\cref{lem:continuousSystem-isTrajectoryOn-map-iff}), and $\varphi$ and $\varphi^{-1}$ are
    Lipschitz, so the distance to $\varphi(x_{\mathrm{eq}})$ and the distance of the preimage to
    $x_{\mathrm{eq}}$ bound each other up to constant factors; the constants of the definition
    are rescaled. The converse is the same statement for $\varphi^{-1}$
    (\cref{lem:continuousSystem-map-map-symm}). -/)]
theorem locallyExponentiallyStableOn_map_iff {φ : E ≃ᴬ[ℝ] E'} :
    (s.map φ).LocallyExponentiallyStableOn (φ '' C) (φ x_eq) ↔
      s.LocallyExponentiallyStableOn C x_eq := by
  refine ⟨fun h => ?_, fun h => locallyExponentiallyStableOn_map_of h φ⟩
  have := locallyExponentiallyStableOn_map_of h φ.symm
  rwa [map_map_symm, φ.symm_image_image, φ.symm_apply_apply] at this

/-- Local exponential stability does not depend on the coordinates. -/
@[blueprint "lem:continuousSystem-locallyExponentiallyStable-map-iff"
  (title := "Local exponential stability in new coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between Banach
    spaces and
    $s$ a system with no controls on $E$. Then $\varphi(x_{\mathrm{eq}})$ is locally
    exponentially stable (\cref{def:continuousSystem-locallyExponentiallyStable}) for the system
    in the coordinates $z = \varphi(x)$ (\cref{def:continuousSystem-map}) if and only if
    $x_{\mathrm{eq}}$ is locally exponentially stable for $s$. -/)
  (proof := /-- The case $C = E$ of
    \cref{lem:continuousSystem-locallyExponentiallyStableOn-map-iff}, since
    $\varphi(E) = E'$. -/)]
theorem locallyExponentiallyStable_map_iff {φ : E ≃ᴬ[ℝ] E'} :
    (s.map φ).LocallyExponentiallyStable (φ x_eq) ↔ s.LocallyExponentiallyStable x_eq := by
  have h := locallyExponentiallyStableOn_map_iff (s := s) (φ := φ) (C := univ) (x_eq := x_eq)
  rwa [image_univ_of_surjective φ.surjective] at h

/-- One direction of `globallyExponentiallyStableOn_map_iff`. -/
private lemma globallyExponentiallyStableOn_map_of (h : s.GloballyExponentiallyStableOn C x_eq)
    (φ : E ≃ᴬ[ℝ] E') :
    (s.map φ).GloballyExponentiallyStableOn (φ '' C) (φ x_eq) := by
  obtain ⟨a, ha, b, hb, hab, hba⟩ := exists_norm_bounds φ x_eq
  obtain ⟨k, hk, γ, hγ, hs⟩ := h
  refine ⟨a * k * b, by positivity, γ, hγ, fun t₀ ht₀ t₁ z hz hz₀ t ht => ?_⟩
  have hx := hs t₀ ht₀ t₁ _ (isTrajectoryOn_map_iff.mp hz) (symm_mem_of_mem_image hz₀) t ht
  calc ‖z t - φ x_eq‖ ≤ a * ‖φ.symm (z t) - x_eq‖ := hab _
    _ ≤ a * (k * (b * ‖z t₀ - φ x_eq‖) * Real.exp (-γ * (t - t₀))) := by
      gcongr; exact hx.trans (by gcongr; exact hba _)
    _ = a * k * b * ‖z t₀ - φ x_eq‖ * Real.exp (-γ * (t - t₀)) := by ring

/-- Global exponential stability relative to a set does not depend on the coordinates. -/
@[blueprint "lem:continuousSystem-globallyExponentiallyStableOn-map-iff"
  (title := "Global exponential stability in new coordinates, relative to a set")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between Banach
    spaces and
    $s$ a system with no controls on $E$. For a set $C \subseteq E$, $\varphi(x_{\mathrm{eq}})$
    is globally exponentially stable relative to $\varphi(C)$
    (\cref{def:continuousSystem-globallyExponentiallyStableOn}) for the system in the
    coordinates $z = \varphi(x)$ (\cref{def:continuousSystem-map}) if and only if
    $x_{\mathrm{eq}}$ is globally exponentially stable relative to $C$ for $s$. -/)
  (proof := /-- Trajectories of the two systems correspond
    (\cref{lem:continuousSystem-isTrajectoryOn-map-iff}), and $\varphi$ and $\varphi^{-1}$ are
    Lipschitz, so the distance to $\varphi(x_{\mathrm{eq}})$ and the distance of the preimage to
    $x_{\mathrm{eq}}$ bound each other up to constant factors; the constants of the definition
    are rescaled. The converse is the same statement for $\varphi^{-1}$
    (\cref{lem:continuousSystem-map-map-symm}). -/)]
theorem globallyExponentiallyStableOn_map_iff {φ : E ≃ᴬ[ℝ] E'} :
    (s.map φ).GloballyExponentiallyStableOn (φ '' C) (φ x_eq) ↔
      s.GloballyExponentiallyStableOn C x_eq := by
  refine ⟨fun h => ?_, fun h => globallyExponentiallyStableOn_map_of h φ⟩
  have := globallyExponentiallyStableOn_map_of h φ.symm
  rwa [map_map_symm, φ.symm_image_image, φ.symm_apply_apply] at this

/-- Global exponential stability does not depend on the coordinates. -/
@[blueprint "lem:continuousSystem-globallyExponentiallyStable-map-iff"
  (title := "Global exponential stability in new coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between Banach
    spaces and
    $s$ a system with no controls on $E$. Then $\varphi(x_{\mathrm{eq}})$ is globally
    exponentially stable (\cref{def:continuousSystem-globallyExponentiallyStable}) for the
    system in the coordinates $z = \varphi(x)$ (\cref{def:continuousSystem-map}) if and only if
    $x_{\mathrm{eq}}$ is globally exponentially stable for $s$. -/)
  (proof := /-- The case $C = E$ of
    \cref{lem:continuousSystem-globallyExponentiallyStableOn-map-iff}, since
    $\varphi(E) = E'$. -/)]
theorem globallyExponentiallyStable_map_iff {φ : E ≃ᴬ[ℝ] E'} :
    (s.map φ).GloballyExponentiallyStable (φ x_eq) ↔ s.GloballyExponentiallyStable x_eq := by
  have h := globallyExponentiallyStableOn_map_iff (s := s) (φ := φ) (C := univ) (x_eq := x_eq)
  rwa [image_univ_of_surjective φ.surjective] at h

/-- One direction of `nonuniformlyExponentiallyStableOn_map_iff`. -/
private lemma nonuniformlyExponentiallyStableOn_map_of
    (h : s.NonuniformlyExponentiallyStableOn C x_eq)
    (φ : E ≃ᴬ[ℝ] E') :
    (s.map φ).NonuniformlyExponentiallyStableOn (φ '' C) (φ x_eq) := by
  obtain ⟨a, ha, b, hb, hab, hba⟩ := exists_norm_bounds φ x_eq
  intro t₀ ht₀
  obtain ⟨k, hk, γ, hγ, hs⟩ := h t₀ ht₀
  refine ⟨a * k * b, by positivity, γ, hγ, fun t₁ z hz hz₀ t ht => ?_⟩
  have hx := hs t₁ _ (isTrajectoryOn_map_iff.mp hz) (symm_mem_of_mem_image hz₀) t ht
  calc ‖z t - φ x_eq‖ ≤ a * ‖φ.symm (z t) - x_eq‖ := hab _
    _ ≤ a * (k * (b * ‖z t₀ - φ x_eq‖) * Real.exp (-γ * (t - t₀))) := by
      gcongr; exact hx.trans (by gcongr; exact hba _)
    _ = a * k * b * ‖z t₀ - φ x_eq‖ * Real.exp (-γ * (t - t₀)) := by ring

/-- Nonuniform exponential stability relative to a set does not depend on the coordinates. -/
@[blueprint "lem:continuousSystem-nonuniformlyExponentiallyStableOn-map-iff"
  (title := "Nonuniform exponential stability in new coordinates, relative to a set")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between Banach
    spaces and
    $s$ a system with no controls on $E$. For a set $C \subseteq E$, $\varphi(x_{\mathrm{eq}})$
    is nonuniformly exponentially stable relative to $\varphi(C)$
    (\cref{def:continuousSystem-nonuniformlyExponentiallyStableOn}) for the system in the
    coordinates $z = \varphi(x)$ (\cref{def:continuousSystem-map}) if and only if
    $x_{\mathrm{eq}}$ is nonuniformly exponentially stable relative to $C$ for $s$. -/)
  (proof := /-- Trajectories of the two systems correspond
    (\cref{lem:continuousSystem-isTrajectoryOn-map-iff}), and $\varphi$ and $\varphi^{-1}$ are
    Lipschitz, so the distance to $\varphi(x_{\mathrm{eq}})$ and the distance of the preimage to
    $x_{\mathrm{eq}}$ bound each other up to constant factors; the constants of the definition
    are rescaled. The converse is the same statement for $\varphi^{-1}$
    (\cref{lem:continuousSystem-map-map-symm}). -/)]
theorem nonuniformlyExponentiallyStableOn_map_iff {φ : E ≃ᴬ[ℝ] E'} :
    (s.map φ).NonuniformlyExponentiallyStableOn (φ '' C) (φ x_eq) ↔
      s.NonuniformlyExponentiallyStableOn C x_eq := by
  refine ⟨fun h => ?_, fun h => nonuniformlyExponentiallyStableOn_map_of h φ⟩
  have := nonuniformlyExponentiallyStableOn_map_of h φ.symm
  rwa [map_map_symm, φ.symm_image_image, φ.symm_apply_apply] at this

/-- Nonuniform exponential stability does not depend on the coordinates. -/
@[blueprint "lem:continuousSystem-nonuniformlyExponentiallyStable-map-iff"
  (title := "Nonuniform exponential stability in new coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between Banach
    spaces and
    $s$ a system with no controls on $E$. Then $\varphi(x_{\mathrm{eq}})$ is nonuniformly
    exponentially stable (\cref{def:continuousSystem-nonuniformlyExponentiallyStable}) for the
    system in the coordinates $z = \varphi(x)$ (\cref{def:continuousSystem-map}) if and only if
    $x_{\mathrm{eq}}$ is nonuniformly exponentially stable for $s$. -/)
  (proof := /-- The case $C = E$ of
    \cref{lem:continuousSystem-nonuniformlyExponentiallyStableOn-map-iff},
    since $\varphi(E) = E'$. -/)]
theorem nonuniformlyExponentiallyStable_map_iff {φ : E ≃ᴬ[ℝ] E'} :
    (s.map φ).NonuniformlyExponentiallyStable (φ x_eq) ↔
      s.NonuniformlyExponentiallyStable x_eq := by
  have h := nonuniformlyExponentiallyStableOn_map_iff (s := s) (φ := φ) (C := univ) (x_eq := x_eq)
  rwa [image_univ_of_surjective φ.surjective] at h

/-- One direction of `globallyExponentiallyStableWithRateOn_map_iff`. -/
private lemma globallyExponentiallyStableWithRateOn_map_of {c : ℝ}
    (h : s.GloballyExponentiallyStableWithRateOn C x_eq c)
    (φ : E ≃ᴬ[ℝ] E') :
    (s.map φ).GloballyExponentiallyStableWithRateOn (φ '' C) (φ x_eq) c := by
  obtain ⟨a, ha, b, hb, hab, hba⟩ := exists_norm_bounds φ x_eq
  obtain ⟨k, hk, hs⟩ := h
  refine ⟨a * k * b, by positivity, fun t₀ ht₀ t₁ z hz hz₀ t ht => ?_⟩
  have hx := hs t₀ ht₀ t₁ _ (isTrajectoryOn_map_iff.mp hz) (symm_mem_of_mem_image hz₀) t ht
  calc ‖z t - φ x_eq‖ ≤ a * ‖φ.symm (z t) - x_eq‖ := hab _
    _ ≤ a * (k * (b * ‖z t₀ - φ x_eq‖) * Real.exp (-c * (t - t₀))) := by
      gcongr; exact hx.trans (by gcongr; exact hba _)
    _ = a * k * b * ‖z t₀ - φ x_eq‖ * Real.exp (-c * (t - t₀)) := by ring

/-- Global exponential stability with a given rate relative to a set does not depend on the
coordinates: the rate is the same and only the constant changes. -/
@[blueprint "lem:continuousSystem-globallyExponentiallyStableWithRateOn-map-iff"
  (title := "Exponential stability with a given rate in new coordinates, relative to a set")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between Banach
    spaces and
    $s$ a system with no controls on $E$. For a set $C \subseteq E$, $\varphi(x_{\mathrm{eq}})$
    is globally exponentially stable with rate $c$ relative to $\varphi(C)$
    (\cref{def:continuousSystem-globallyExponentiallyStableWithRateOn}) for the system in the
    coordinates $z = \varphi(x)$ (\cref{def:continuousSystem-map}) if and only if
    $x_{\mathrm{eq}}$ is globally exponentially stable with rate $c$ relative to $C$ for $s$.
    The rate is the same in both coordinate systems. -/)
  (proof := /-- Trajectories of the two systems correspond
    (\cref{lem:continuousSystem-isTrajectoryOn-map-iff}), and $\varphi$ and $\varphi^{-1}$ are
    Lipschitz, so the distance to $\varphi(x_{\mathrm{eq}})$ and the distance of the preimage to
    $x_{\mathrm{eq}}$ bound each other up to constant factors; the constants of the definition
    are rescaled. The converse is the same statement for $\varphi^{-1}$
    (\cref{lem:continuousSystem-map-map-symm}). -/)]
theorem globallyExponentiallyStableWithRateOn_map_iff {φ : E ≃ᴬ[ℝ] E'} {c : ℝ} :
    (s.map φ).GloballyExponentiallyStableWithRateOn (φ '' C) (φ x_eq) c ↔
      s.GloballyExponentiallyStableWithRateOn C x_eq c := by
  refine ⟨fun h => ?_, fun h => globallyExponentiallyStableWithRateOn_map_of h φ⟩
  have := globallyExponentiallyStableWithRateOn_map_of h φ.symm
  rwa [map_map_symm, φ.symm_image_image, φ.symm_apply_apply] at this

/-- Global exponential stability with a given rate does not depend on the coordinates: the rate is
the same and only the constant changes. -/
@[blueprint "lem:continuousSystem-globallyExponentiallyStableWithRate-map-iff"
  (title := "Global exponential stability with a given rate in new coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between Banach
    spaces and
    $s$ a system with no controls on $E$. Then $\varphi(x_{\mathrm{eq}})$ is globally
    exponentially stable with rate $c$
    (\cref{def:continuousSystem-globallyExponentiallyStableWithRate}) for the system in the
    coordinates $z = \varphi(x)$ (\cref{def:continuousSystem-map}) if and only if
    $x_{\mathrm{eq}}$ is globally exponentially stable with rate $c$ for $s$. The rate is the
    same in both coordinate systems. -/)
  (proof := /-- The case $C = E$ of
    \cref{lem:continuousSystem-globallyExponentiallyStableWithRateOn-map-iff}, since $\varphi(E)
    = E'$. -/)]
theorem globallyExponentiallyStableWithRate_map_iff {φ : E ≃ᴬ[ℝ] E'} {c : ℝ} :
    (s.map φ).GloballyExponentiallyStableWithRate (φ x_eq) c ↔
      s.GloballyExponentiallyStableWithRate x_eq c := by
  have h :=
    globallyExponentiallyStableWithRateOn_map_iff (s := s) (φ := φ) (C := univ)
      (x_eq := x_eq) (c := c)
  rwa [image_univ_of_surjective φ.surjective] at h

/-! ### Boundedness -/

variable {x_c : E}

/-- One direction of `uniformlyBoundedOn_map_iff`. -/
private lemma uniformlyBoundedOn_map_of (h : s.UniformlyBoundedOn C x_c) (φ : E ≃ᴬ[ℝ] E') :
    (s.map φ).UniformlyBoundedOn (φ '' C) (φ x_c) := by
  obtain ⟨a, ha, b, hb, hab, hba⟩ := exists_norm_bounds φ x_c
  obtain ⟨c, hc, hs⟩ := h
  refine ⟨c / b, div_pos hc hb, fun α hα hαc => ?_⟩
  obtain ⟨β, hβ, hs⟩ := hs (b * α) (by positivity) ((lt_div_iff₀' hb).mp hαc)
  refine ⟨a * β, by positivity, fun t₀ ht₀ t₁ z hz hz₀ hzα t ht => (hab _).trans ?_⟩
  gcongr
  exact hs t₀ ht₀ t₁ _ (isTrajectoryOn_map_iff.mp hz) (symm_mem_of_mem_image hz₀)
    ((hba _).trans (by gcongr)) t ht

/-- Uniform boundedness relative to a set does not depend on the coordinates. -/
@[blueprint "lem:continuousSystem-uniformlyBoundedOn-map-iff"
  (title := "Uniform boundedness in new coordinates, relative to a set")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between Banach
    spaces and
    $s$ a system with no controls on $E$. For a set $C \subseteq E$ and a point $x_c \in E$, the
    trajectories of the system in the coordinates $z = \varphi(x)$
    (\cref{def:continuousSystem-map}) are uniformly bounded about $\varphi(x_c)$ relative to
    $\varphi(C)$ (\cref{def:continuousSystem-uniformlyBoundedOn}) if and only if the
    trajectories of $s$ are uniformly bounded about $x_c$ relative to $C$. -/)
  (proof := /-- Trajectories of the two systems correspond
    (\cref{lem:continuousSystem-isTrajectoryOn-map-iff}), and $\varphi$ and $\varphi^{-1}$ are
    Lipschitz, so the distance to $\varphi(x_c)$ and the distance of the preimage to $x_c$ bound
    each other up to constant factors; the constants of the definition are rescaled. The
    converse is the same statement for $\varphi^{-1}$
    (\cref{lem:continuousSystem-map-map-symm}). -/)]
theorem uniformlyBoundedOn_map_iff {φ : E ≃ᴬ[ℝ] E'} :
    (s.map φ).UniformlyBoundedOn (φ '' C) (φ x_c) ↔ s.UniformlyBoundedOn C x_c := by
  refine ⟨fun h => ?_, fun h => uniformlyBoundedOn_map_of h φ⟩
  have := uniformlyBoundedOn_map_of h φ.symm
  rwa [map_map_symm, φ.symm_image_image, φ.symm_apply_apply] at this

/-- Uniform boundedness does not depend on the coordinates. -/
@[blueprint "lem:continuousSystem-uniformlyBounded-map-iff"
  (title := "Uniform boundedness in new coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between Banach
    spaces and
    $s$ a system with no controls on $E$. For a point $x_c \in E$, the trajectories of the
    system in the coordinates $z = \varphi(x)$ (\cref{def:continuousSystem-map}) are uniformly
    bounded about $\varphi(x_c)$ (\cref{def:continuousSystem-uniformlyBounded}) if and only if
    the trajectories of $s$ are uniformly bounded about $x_c$. -/)
  (proof := /-- The case $C = E$ of \cref{lem:continuousSystem-uniformlyBoundedOn-map-iff}, since
    $\varphi(E) = E'$. -/)]
theorem uniformlyBounded_map_iff {φ : E ≃ᴬ[ℝ] E'} :
    (s.map φ).UniformlyBounded (φ x_c) ↔ s.UniformlyBounded x_c := by
  have h := uniformlyBoundedOn_map_iff (s := s) (φ := φ) (C := univ) (x_c := x_c)
  rwa [image_univ_of_surjective φ.surjective] at h

/-- One direction of `globallyUniformlyBoundedOn_map_iff`. -/
private lemma globallyUniformlyBoundedOn_map_of (h : s.GloballyUniformlyBoundedOn C x_c)
    (φ : E ≃ᴬ[ℝ] E') :
    (s.map φ).GloballyUniformlyBoundedOn (φ '' C) (φ x_c) := by
  obtain ⟨a, ha, b, hb, hab, hba⟩ := exists_norm_bounds φ x_c
  intro α hα
  obtain ⟨β, hβ, hs⟩ := h (b * α) (by positivity)
  refine ⟨a * β, by positivity, fun t₀ ht₀ t₁ z hz hz₀ hzα t ht => (hab _).trans ?_⟩
  gcongr
  exact hs t₀ ht₀ t₁ _ (isTrajectoryOn_map_iff.mp hz) (symm_mem_of_mem_image hz₀)
    ((hba _).trans (by gcongr)) t ht

/-- Global uniform boundedness relative to a set does not depend on the coordinates. -/
@[blueprint "lem:continuousSystem-globallyUniformlyBoundedOn-map-iff"
  (title := "Global uniform boundedness in new coordinates, relative to a set")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between Banach
    spaces and
    $s$ a system with no controls on $E$. For a set $C \subseteq E$ and a point $x_c \in E$, the
    trajectories of the system in the coordinates $z = \varphi(x)$
    (\cref{def:continuousSystem-map}) are globally uniformly bounded about $\varphi(x_c)$
    relative to $\varphi(C)$ (\cref{def:continuousSystem-globallyUniformlyBoundedOn}) if and
    only if the trajectories of $s$ are globally uniformly bounded about $x_c$ relative to $C$. -/)
  (proof := /-- Trajectories of the two systems correspond
    (\cref{lem:continuousSystem-isTrajectoryOn-map-iff}), and $\varphi$ and $\varphi^{-1}$ are
    Lipschitz, so the distance to $\varphi(x_c)$ and the distance of the preimage to $x_c$ bound
    each other up to constant factors; the constants of the definition are rescaled. The
    converse is the same statement for $\varphi^{-1}$
    (\cref{lem:continuousSystem-map-map-symm}). -/)]
theorem globallyUniformlyBoundedOn_map_iff {φ : E ≃ᴬ[ℝ] E'} :
    (s.map φ).GloballyUniformlyBoundedOn (φ '' C) (φ x_c) ↔
      s.GloballyUniformlyBoundedOn C x_c := by
  refine ⟨fun h => ?_, fun h => globallyUniformlyBoundedOn_map_of h φ⟩
  have := globallyUniformlyBoundedOn_map_of h φ.symm
  rwa [map_map_symm, φ.symm_image_image, φ.symm_apply_apply] at this

/-- Global uniform boundedness does not depend on the coordinates. -/
@[blueprint "lem:continuousSystem-globallyUniformlyBounded-map-iff"
  (title := "Global uniform boundedness in new coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between Banach
    spaces and
    $s$ a system with no controls on $E$. For a point $x_c \in E$, the trajectories of the
    system in the coordinates $z = \varphi(x)$ (\cref{def:continuousSystem-map}) are globally
    uniformly bounded about $\varphi(x_c)$
    (\cref{def:continuousSystem-globallyUniformlyBounded}) if and only if the trajectories of
    $s$ are globally uniformly bounded about $x_c$. -/)
  (proof := /-- The case $C = E$ of \cref{lem:continuousSystem-globallyUniformlyBoundedOn-map-iff},
    since
    $\varphi(E) = E'$. -/)]
theorem globallyUniformlyBounded_map_iff {φ : E ≃ᴬ[ℝ] E'} :
    (s.map φ).GloballyUniformlyBounded (φ x_c) ↔ s.GloballyUniformlyBounded x_c := by
  have h := globallyUniformlyBoundedOn_map_iff (s := s) (φ := φ) (C := univ) (x_c := x_c)
  rwa [image_univ_of_surjective φ.surjective] at h

end ContinuousSystem
