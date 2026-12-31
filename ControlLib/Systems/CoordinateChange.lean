/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import ControlLib.Systems.Continuous
public import ControlLib.Norms.Defs
public import Mathlib.Topology.Algebra.ContinuousAffineEquiv
public import Architect

/-!
# `Systems.CoordinateChange` — a continuous-time system in new coordinates

For a system `ẋ = F(t, x, u)` on `E` and an invertible continuous affine map `φ : E → E'`,
`φ(x) = L x + b`, the system in the coordinates `z = φ(x)` is `ż = L F(t, φ⁻¹ z, u)`.  This is
`ContinuousSystem.changeCoordinates`.  Trajectories, invariant sets, forward completeness,
uniqueness of
solutions and the state transition map of the two systems correspond.

Uses: shifting an equilibrium to the origin (`φ` a translation), a similarity transformation
(`φ` linear), and measuring a system on a finite-dimensional space in a chosen norm (`φ` the
identity onto the space carrying the norm; `ContinuousSystem.withVectorNorm`).

The map is affine because that is the case in which every notion transfers with no side
condition.  A nonlinear change of coordinates `z = φ(x)` gives `ż = Dφ(φ⁻¹ z) F(t, φ⁻¹ z, u)`,
and each notion then asks for some regularity of `φ`; that generalization is future work.
-/

@[expose] public section

open Set

namespace ContinuousSystem

variable {E E' E'' U Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup E''] [NormedSpace ℝ E'']

/-! ### The system in new coordinates -/

/-- A linear isomorphism is a change of coordinates: it can be used wherever an invertible
continuous affine map is asked for. -/
instance : Coe (E ≃L[ℝ] E') (E ≃ᴬ[ℝ] E') := ⟨ContinuousLinearEquiv.toContinuousAffineEquiv⟩

/-- The system `s` in the coordinates `z = φ x`, for an invertible continuous affine map `φ` with
linear part `L`: `ż = L F(t, φ⁻¹ z, u)`. -/
@[blueprint "def:continuousSystem-changeCoordinates"
  (title := "A system in new coordinates")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between normed
    spaces, with
    continuous inverse, and let $L$ be its linear part, so that $\varphi(x) - \varphi(y) = L(x -
    y)$. For a continuous-time system $\dot x = F(t, x, u)$ on $E$
    (\cref{def:continuousSystem}), the system \emph{in the coordinates} $z = \varphi(x)$ is the
    system on $E'$ \[ \dot z = L\,F(t, \varphi^{-1}(z), u). \] -/)]
def changeCoordinates (s : ContinuousSystem E U) (φ : E ≃ᴬ[ℝ] E') : ContinuousSystem E' U where
  F := fun t z u => (φ : E →ᴬ[ℝ] E').contLinear (s.F t (φ.symm z) u)

@[simp] lemma changeCoordinates_F (s : ContinuousSystem E U) (φ : E ≃ᴬ[ℝ] E') (t : ℝ) (z : E')
    (u : U) :
    (s.changeCoordinates φ).F t z u = (φ : E →ᴬ[ℝ] E').contLinear (s.F t (φ.symm z) u) := rfl

/-- The linear part of an invertible continuous affine map carries differences to differences. -/
private lemma contLinear_sub (φ : E ≃ᴬ[ℝ] E') (x y : E) :
    (φ : E →ᴬ[ℝ] E').contLinear (x - y) = φ x - φ y := by
  simpa using (φ : E →ᴬ[ℝ] E').contLinear_apply_vsub x y

/-- The linear part of the inverse undoes the linear part. -/
private lemma contLinear_symm_contLinear (φ : E ≃ᴬ[ℝ] E') (v : E) :
    (φ.symm : E' →ᴬ[ℝ] E).contLinear ((φ : E →ᴬ[ℝ] E').contLinear v) = v := by
  have h := contLinear_sub φ v 0
  rw [sub_zero] at h
  rw [h, contLinear_sub φ.symm]
  simp

/-- The linear part of a composition is the composition of the linear parts. -/
private lemma contLinear_trans (φ : E ≃ᴬ[ℝ] E') (ψ : E' ≃ᴬ[ℝ] E'') (v : E) :
    ((φ.trans ψ : E ≃ᴬ[ℝ] E'') : E →ᴬ[ℝ] E'').contLinear v =
      (ψ : E' →ᴬ[ℝ] E'').contLinear ((φ : E →ᴬ[ℝ] E').contLinear v) := by
  rw [ContinuousAffineEquiv.trans_toContinuousAffineMap, ContinuousAffineMap.comp_contLinear]
  rfl

/-- The identity change of coordinates does nothing. -/
@[simp, blueprint "lem:continuousSystem-changeCoordinates-refl"
  (title := "The identity change of coordinates")
  (latexEnv := "lemma")
  (statement := /-- The system in the coordinates of the identity map
    (\cref{def:continuousSystem-changeCoordinates}) is the
    system itself. -/)
  (proof := /-- The linear part of the identity is the identity. -/)]
theorem changeCoordinates_refl (s : ContinuousSystem E U) :
    s.changeCoordinates (ContinuousAffineEquiv.refl ℝ E) = s := by
  ext t x u
  have h := contLinear_sub (ContinuousAffineEquiv.refl ℝ E) (s.F t x u) 0
  simpa using h

/-- Two changes of coordinates in a row are the change of coordinates by their composition. -/
@[blueprint "lem:continuousSystem-changeCoordinates-changeCoordinates"
  (title := "Two changes of coordinates in a row")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ and $\psi : E' \to E''$ be invertible continuous
    affine maps.
    Changing coordinates by $\varphi$ and then by $\psi$
    (\cref{def:continuousSystem-changeCoordinates}) gives
    the system in the coordinates $z = \psi(\varphi(x))$. -/)
  (proof := /-- The linear part of $\psi \circ \varphi$ is the composition of the linear parts. -/)]
theorem changeCoordinates_changeCoordinates (s : ContinuousSystem E U) (φ : E ≃ᴬ[ℝ] E')
    (ψ : E' ≃ᴬ[ℝ] E'') :
    (s.changeCoordinates φ).changeCoordinates ψ = s.changeCoordinates (φ.trans ψ) := by
  ext t z u
  simp only [changeCoordinates_F, contLinear_trans]
  rfl

/-- Changing coordinates and changing back gives the original system. -/
@[simp, blueprint "lem:continuousSystem-changeCoordinates-changeCoordinates-symm"
  (title := "Changing coordinates and changing back")
  (latexEnv := "lemma")
  (statement := /-- Changing coordinates by $\varphi$ and then by $\varphi^{-1}$
    (\cref{def:continuousSystem-changeCoordinates}) gives the original system. -/)
  (proof := /-- The linear part of $\varphi^{-1}$ is the inverse of the linear part of $\varphi$.
    -/)]
theorem changeCoordinates_changeCoordinates_symm (s : ContinuousSystem E U) (φ : E ≃ᴬ[ℝ] E') :
    (s.changeCoordinates φ).changeCoordinates φ.symm = s := by
  ext t x u
  simp only [changeCoordinates_F, contLinear_symm_contLinear, ContinuousAffineEquiv.symm_symm,
    ContinuousAffineEquiv.symm_apply_apply]

/-- Applying an input signal commutes with a change of coordinates. -/
@[blueprint "lem:continuousSystem-forcedBy-changeCoordinates"
  (title := "Input signals and changes of coordinates")
  (latexEnv := "lemma")
  (statement := /-- For an input signal $u$, the system in new coordinates
    (\cref{def:continuousSystem-changeCoordinates})
    forced by $u$ (\cref{def:continuousSystem-forcedBy}) is the system forced by $u$, in new
    coordinates. -/)
  (proof := /-- Both have the state equation $\dot z = L\,F(t, \varphi^{-1}(z), u(t))$. -/)]
theorem forcedBy_changeCoordinates (s : ContinuousSystem E U) (φ : E ≃ᴬ[ℝ] E') (u : ℝ → U) :
    (s.changeCoordinates φ).forcedBy u = (s.forcedBy u).changeCoordinates φ := rfl

/-- A system with outputs in the coordinates `z = φ x`: the state equation of
`ContinuousSystem.changeCoordinates`, and the output equation `y = h(t, φ⁻¹ z, u)`. -/
@[blueprint "def:continuousSystemWithOutput-changeCoordinates"
  (title := "A system with outputs in new coordinates")
  (statement := /-- For a continuous-time system with outputs
    (\cref{def:continuousSystemWithOutput}) and an
    invertible continuous affine map $\varphi$, the system \emph{in the coordinates} $z =
    \varphi(x)$ has the state equation of \cref{def:continuousSystem-changeCoordinates} and the
    output
    equation $y = h(t, \varphi^{-1}(z), u)$. -/)]
def _root_.ContinuousSystemWithOutput.changeCoordinates (s : ContinuousSystemWithOutput E U Y)
    (φ : E ≃ᴬ[ℝ] E') : ContinuousSystemWithOutput E' U Y where
  toContinuousSystem := s.toContinuousSystem.changeCoordinates φ
  h := fun t z u => s.h t (φ.symm z) u

/-! ### Trajectories -/

section Trajectories

variable [CompleteSpace E] [CompleteSpace E'] {s : ContinuousSystem E Unit} {φ : E ≃ᴬ[ℝ] E'}

/-- A change of coordinates carries trajectories to trajectories. -/
@[blueprint "lem:continuousSystem-isTrajectoryOn-changeCoordinates"
  (title := "A change of coordinates carries trajectories to trajectories")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between Banach
    spaces and
    $s$ a system with no controls on $E$. If $x$ is a trajectory of $s$ on $I$
    (\cref{def:continuousSystem-isTrajectoryOn}), then $\varphi \circ x$ is a trajectory on $I$
    of the system in the coordinates $z = \varphi(x)$
    (\cref{def:continuousSystem-changeCoordinates}). -/)
  (proof := /-- Write $\varphi(x) = \varphi(0) + L x$ with $L$ the linear part of $\varphi$, and
    apply
    \cref{lem:continuousSystem-isTrajectoryOn-semiconj}. -/)]
theorem IsTrajectoryOn.changeCoordinates {x : ℝ → E} {I : Set ℝ} (h : s.IsTrajectoryOn x I)
    (φ : E ≃ᴬ[ℝ] E') : (s.changeCoordinates φ).IsTrajectoryOn (fun t => φ (x t)) I := by
  have hφ : ∀ p : E, φ 0 + (φ : E →ᴬ[ℝ] E').contLinear p = φ p := fun p => by
    have := contLinear_sub φ p 0
    rw [sub_zero] at this
    rw [this]; abel
  refine (h.semiconj (s' := s.changeCoordinates φ) (φ : E →ᴬ[ℝ] E').contLinear
    (φ 0) fun t p => ?_).congr
    fun t _ => hφ (x t)
  rw [hφ p, vectorField_apply, changeCoordinates_F, ContinuousAffineEquiv.symm_apply_apply,
    vectorField_apply]

/-- **Trajectories in new coordinates.**  `z` is a trajectory of the system in the coordinates
`z = φ x` exactly when `φ⁻¹ ∘ z` is a trajectory of the original system. -/
@[blueprint "lem:continuousSystem-isTrajectoryOn-changeCoordinates-iff"
  (title := "Trajectories in new coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between Banach
    spaces and
    $s$ a system with no controls on $E$. A map $z : \mathbb{R} \to E'$ is a trajectory on $I$
    of the system in the coordinates $z = \varphi(x)$
    (\cref{def:continuousSystem-changeCoordinates}) if and
    only if $\varphi^{-1} \circ z$ is a trajectory of $s$ on $I$
    (\cref{def:continuousSystem-isTrajectoryOn}). -/)
  (proof := /-- Both directions are \cref{lem:continuousSystem-isTrajectoryOn-changeCoordinates},
    for
    $\varphi^{-1}$ and
    for $\varphi$, with \cref{lem:continuousSystem-changeCoordinates-changeCoordinates-symm}. -/)]
theorem isTrajectoryOn_changeCoordinates_iff {z : ℝ → E'} {I : Set ℝ} :
    (s.changeCoordinates φ).IsTrajectoryOn z I ↔ s.IsTrajectoryOn (fun t => φ.symm (z t)) I := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simpa using h.changeCoordinates φ.symm
  · simpa using h.changeCoordinates φ

/-- One direction of `isForwardInvariant_changeCoordinates_iff`. -/
private lemma isForwardInvariant_changeCoordinates_of {S : Set E} (h : s.IsForwardInvariant S)
    (φ : E ≃ᴬ[ℝ] E') :
    (s.changeCoordinates φ).IsForwardInvariant (φ '' S) := by
  intro t₀ t₁ z hz hz₀ t ht
  obtain ⟨c, hc, hcz⟩ := hz₀
  have hx₀ : φ.symm (z t₀) ∈ S := by rw [← hcz, φ.symm_apply_apply]; exact hc
  exact ⟨φ.symm (z t), h t₀ t₁ _ (isTrajectoryOn_changeCoordinates_iff.mp hz) hx₀ t ht,
    φ.apply_symm_apply _⟩

/-- A set is forward invariant exactly when its image is forward invariant for the system in new
coordinates. -/
@[blueprint "lem:continuousSystem-isForwardInvariant-changeCoordinates-iff"
  (title := "Forward invariance in new coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between Banach
    spaces and
    $s$ a system with no controls on $E$. A set $\varphi(S)$ is forward invariant
    (\cref{def:continuousSystem-isForwardInvariant}) for the system in the coordinates $z =
    \varphi(x)$ (\cref{def:continuousSystem-changeCoordinates}) if and only if $S$ is forward
    invariant for
    $s$. -/)
  (proof := /-- Trajectories of the two systems correspond
    (\cref{lem:continuousSystem-isTrajectoryOn-changeCoordinates-iff}); the converse is the same
    statement for
    $\varphi^{-1}$ (\cref{lem:continuousSystem-changeCoordinates-changeCoordinates-symm}). -/)]
theorem isForwardInvariant_changeCoordinates_iff {S : Set E} :
    (s.changeCoordinates φ).IsForwardInvariant (φ '' S) ↔ s.IsForwardInvariant S := by
  refine ⟨fun h => ?_, fun h => isForwardInvariant_changeCoordinates_of h φ⟩
  have := isForwardInvariant_changeCoordinates_of h φ.symm
  rwa [changeCoordinates_changeCoordinates_symm, φ.symm_image_image] at this

/-- One direction of `isForwardCompleteOn_changeCoordinates_iff`. -/
private lemma isForwardCompleteOn_changeCoordinates_of {t₀ : ℝ} {S : Set E}
    (h : s.IsForwardCompleteOn t₀ S)
    (φ : E ≃ᴬ[ℝ] E') :
    (s.changeCoordinates φ).IsForwardCompleteOn t₀ (φ '' S) := by
  intro t₁ z ht hz hz₀
  obtain ⟨c, hc, hcz⟩ := hz₀
  have hx₀ : φ.symm (z t₀) ∈ S := by rw [← hcz, φ.symm_apply_apply]; exact hc
  obtain ⟨y, hy, hyx⟩ := h t₁ _ ht (isTrajectoryOn_changeCoordinates_iff.mp hz) hx₀
  refine ⟨fun t => φ (y t), hy.changeCoordinates φ, fun t ht => ?_⟩
  simp only [hyx ht, φ.apply_symm_apply]

/-- A system is forward complete from a set exactly when the system in new coordinates is forward
complete from its image. -/
@[blueprint "lem:continuousSystem-isForwardCompleteOn-changeCoordinates-iff"
  (title := "Forward completeness from a set in new coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between Banach
    spaces and
    $s$ a system with no controls on $E$. At a time $t_0$, the system in the coordinates $z =
    \varphi(x)$ (\cref{def:continuousSystem-changeCoordinates}) is forward complete from
    $\varphi(S)$
    (\cref{def:continuousSystem-isForwardCompleteOn}) if and only if $s$ is forward complete
    from $S$. -/)
  (proof := /-- Trajectories of the two systems correspond
    (\cref{lem:continuousSystem-isTrajectoryOn-changeCoordinates-iff}); the converse is the same
    statement for
    $\varphi^{-1}$ (\cref{lem:continuousSystem-changeCoordinates-changeCoordinates-symm}). -/)]
theorem isForwardCompleteOn_changeCoordinates_iff {t₀ : ℝ} {S : Set E} :
    (s.changeCoordinates φ).IsForwardCompleteOn t₀ (φ '' S) ↔ s.IsForwardCompleteOn t₀ S := by
  refine ⟨fun h => ?_, fun h => isForwardCompleteOn_changeCoordinates_of h φ⟩
  have := isForwardCompleteOn_changeCoordinates_of h φ.symm
  rwa [changeCoordinates_changeCoordinates_symm, φ.symm_image_image] at this

/-- Forward completeness does not depend on the coordinates. -/
@[blueprint "lem:continuousSystem-isForwardComplete-changeCoordinates-iff"
  (title := "Forward completeness in new coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between Banach
    spaces and
    $s$ a system with no controls on $E$. Then the system in the coordinates $z = \varphi(x)$
    (\cref{def:continuousSystem-changeCoordinates}) is forward complete
    (\cref{def:continuousSystem-isForwardComplete}) if and only if $s$ is. -/)
  (proof := /-- The case $S = E$ of
    \cref{lem:continuousSystem-isForwardCompleteOn-changeCoordinates-iff}, since
    $\varphi(E) = E'$. -/)]
theorem isForwardComplete_changeCoordinates_iff : (s.changeCoordinates φ).IsForwardComplete ↔
  s.IsForwardComplete := by
  have hu : (φ : E → E') '' univ = univ := image_univ_of_surjective φ.surjective
  refine forall_congr' fun t₀ => ?_
  rw [← hu]
  exact isForwardCompleteOn_changeCoordinates_iff

/-- One direction of `hasUniqueSolutionsOn_changeCoordinates_iff`. -/
private lemma hasUniqueSolutionsOn_changeCoordinates_of {S : Set E} (h : s.HasUniqueSolutionsOn S)
    (φ : E ≃ᴬ[ℝ] E') :
    (s.changeCoordinates φ).HasUniqueSolutionsOn (φ '' S) := by
  intro t₀ t₁ z w hz hw hzS hwS h₀ t ht
  have hS : ∀ {v : ℝ → E'}, MapsTo v (Icc t₀ t₁) (φ '' S) →
      MapsTo (fun τ => φ.symm (v τ)) (Icc t₀ t₁) S := fun hv τ hτ => by
    obtain ⟨c, hc, hcv⟩ := hv hτ
    simp only [← hcv, φ.symm_apply_apply]; exact hc
  exact φ.symm.injective (h t₀ t₁ _ _ (isTrajectoryOn_changeCoordinates_iff.mp hz)
    (isTrajectoryOn_changeCoordinates_iff.mp hw) (hS hzS) (hS hwS) (congrArg φ.symm h₀) ht)

/-- A system has unique solutions in a region exactly when the system in new coordinates has
unique solutions in its image. -/
@[blueprint "lem:continuousSystem-hasUniqueSolutionsOn-changeCoordinates-iff"
  (title := "Uniqueness of solutions in new coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between Banach
    spaces and
    $s$ a system with no controls on $E$. Then the system in the coordinates $z = \varphi(x)$
    (\cref{def:continuousSystem-changeCoordinates}) has unique solutions in $\varphi(D)$
    (\cref{def:continuousSystem-hasUniqueSolutionsOn}) if and only if $s$ has unique solutions
    in $D$. -/)
  (proof := /-- Trajectories of the two systems correspond
    (\cref{lem:continuousSystem-isTrajectoryOn-changeCoordinates-iff}) and $\varphi^{-1}$ is
    injective; the
    converse is the same statement for $\varphi^{-1}$
    (\cref{lem:continuousSystem-changeCoordinates-changeCoordinates-symm}). -/)]
theorem hasUniqueSolutionsOn_changeCoordinates_iff {D : Set E} :
    (s.changeCoordinates φ).HasUniqueSolutionsOn (φ '' D) ↔ s.HasUniqueSolutionsOn D := by
  refine ⟨fun h => ?_, fun h => hasUniqueSolutionsOn_changeCoordinates_of h φ⟩
  have := hasUniqueSolutionsOn_changeCoordinates_of h φ.symm
  rwa [changeCoordinates_changeCoordinates_symm, φ.symm_image_image] at this

/-- The existence interval of a trajectory does not depend on the coordinates. -/
@[blueprint "lem:continuousSystem-existenceInterval-changeCoordinates"
  (title := "The existence interval in new coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between Banach
    spaces and
    $s$ a system with no controls on $E$. The existence interval
    (\cref{def:continuousSystem-existenceInterval}) from $\varphi(x_0)$ at time $t_0$ of the
    system in the coordinates $z = \varphi(x)$ (\cref{def:continuousSystem-changeCoordinates}) is
    the
    existence interval of $s$ from $x_0$ at time $t_0$. -/)
  (proof := /-- Trajectories of the two systems correspond
    (\cref{lem:continuousSystem-isTrajectoryOn-changeCoordinates-iff}). -/)]
theorem existenceInterval_changeCoordinates (t₀ : ℝ) (x₀ : E) :
    (s.changeCoordinates φ).existenceInterval t₀ (φ x₀) = s.existenceInterval t₀ x₀ := by
  ext t
  refine and_congr_right fun _ => ⟨fun ⟨z, hz₀, hz⟩ => ?_, fun ⟨x, hx₀, hx⟩ => ?_⟩
  · exact ⟨fun τ => φ.symm (z τ), by simp only [hz₀, φ.symm_apply_apply],
      isTrajectoryOn_changeCoordinates_iff.mp hz⟩
  · exact ⟨fun τ => φ (x τ), by simp only [hx₀], hx.changeCoordinates φ⟩

/-- **The state transition map in new coordinates**: for a system with unique solutions,
`φ'(t; t₀, φ x₀) = φ (φ(t; t₀, x₀))`. -/
@[blueprint "lem:continuousSystem-stateTransitionMap-changeCoordinates"
  (title := "The state transition map in new coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E \to E'$ be an invertible continuous affine map between Banach
    spaces and
    $s$ a system with no controls on $E$. If $s$ has unique solutions
    (\cref{def:continuousSystem-hasUniqueSolutions}), then the state transition map $\varphi'$
    (\cref{def:continuousSystem-stateTransitionMap}) of the system in the coordinates $z =
    \varphi(x)$ (\cref{def:continuousSystem-changeCoordinates}) is \[ \varphi'(t; t_0,
    \varphi(x_0)) =
    \varphi\big(\varphi_s(t; t_0, x_0)\big), \] where $\varphi_s$ is the state transition map of
    $s$. -/)
  (proof := /-- The existence intervals agree
    (\cref{lem:continuousSystem-existenceInterval-changeCoordinates}).
    Inside,
    the two values are the values at $t$ of trajectories that correspond
    (\cref{lem:continuousSystem-isTrajectoryOn-changeCoordinates-iff}) and start at corresponding
    states,
    which agree by uniqueness; outside, both sides are $\varphi(x_0)$. -/)]
theorem stateTransitionMap_changeCoordinates (hu : s.HasUniqueSolutions) (t t₀ : ℝ) (x₀ : E) :
    (s.changeCoordinates φ).stateTransitionMap t t₀ (φ x₀) = φ (s.stateTransitionMap t t₀ x₀) := by
  by_cases ht : t ∈ s.existenceInterval t₀ x₀
  · obtain ⟨x, hx₀, hx, hxe⟩ := exists_isTrajectoryOn_stateTransitionMap_eq ht
    obtain ⟨z, hz₀, hz, hze⟩ := exists_isTrajectoryOn_stateTransitionMap_eq
      (s := s.changeCoordinates φ) (existenceInterval_changeCoordinates (φ := φ) t₀ x₀ ▸ ht)
    have h :=
      hu t₀ t _ x (isTrajectoryOn_changeCoordinates_iff.mp hz) hx (mapsTo_univ _ _) (mapsTo_univ _
      _)
      (by simp only [hz₀, hx₀, φ.symm_apply_apply]) (right_mem_Icc.mpr ht.1)
    rw [hze, hxe, ← h, φ.apply_symm_apply]
  · rw [stateTransitionMap_of_notMem ht,
      stateTransitionMap_of_notMem (existenceInterval_changeCoordinates (φ := φ) t₀ x₀ ▸ ht)]

end Trajectories

/-! ### A system measured in a chosen norm -/

/-- The system `s` on the space `E` carrying the norm `N`: the same state equation, with the state
space normed by `N`.  It is `s` in the coordinates of the identity onto `WithVectorNorm N`. -/
@[blueprint "def:continuousSystem-withVectorNorm"
  (title := "A system measured in a chosen norm")
  (statement := /-- Let $E$ be a finite-dimensional normed space, $N$ a norm on $E$
    (\cref{def:vectorNorm}) and
    $s$ a continuous-time system on $E$. The system $s$ \emph{measured in} $N$ is $s$ in the
    coordinates (\cref{def:continuousSystem-changeCoordinates}) of the identity from $E$ onto $E$
    carrying $N$
    (\cref{def:withVectorNorm-continuousLinearEquiv}): the same state equation, on the state
    space normed by $N$. -/)]
noncomputable def withVectorNorm [FiniteDimensional ℝ E] (s : ContinuousSystem E U)
    (N : VectorNorm ℝ E) : ContinuousSystem (WithVectorNorm N) U :=
  s.changeCoordinates (WithVectorNorm.continuousLinearEquiv N).toContinuousAffineEquiv

/-- The state equation of a system measured in a chosen norm is the original one. -/
@[simp] theorem withVectorNorm_F [FiniteDimensional ℝ E] (s : ContinuousSystem E U)
    (N : VectorNorm ℝ E) (t : ℝ) (x : WithVectorNorm N) (u : U) :
    ((s.withVectorNorm N).F t x u).vec = s.F t x.vec u := rfl

end ContinuousSystem
