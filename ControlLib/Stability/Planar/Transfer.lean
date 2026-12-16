/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import ControlLib.Stability.Planar.Defs
public import ControlLib.Stability.Planar.LimitSet
public import ControlLib.Stability.Planar.EnclosedRegion
public import ControlLib.Stability.Planar.ZeroIndex
import all ControlLib.Stability.Planar.LimitSet
import all ControlLib.Stability.Planar.WindingIntegral
import all ControlLib.Stability.Planar.SimpleClosedCurve
import all ControlLib.Stability.Planar.FieldIndexSum
import all ControlLib.Stability.Planar.EnclosedRegion
import all ControlLib.Stability.Planar.ZeroIndex

/-!
# Planar systems in the complex plane
-/

@[expose] public section

-- these lemmas only serve the files that `import all` this one
set_option linter.privateModule false

open Filter Set Topology Bornology

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### Periodic trajectories -/

namespace ContinuousSystem.IsPeriodicTrajectory

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {s : ContinuousSystem E Unit Y} {f : E → E} {φ : ℝ → E} {T : ℝ}

private lemma continuous (hφ : s.IsPeriodicTrajectory φ T) : Continuous φ :=
  continuousOn_univ.1 (hφ.isTrajectory.isTrajectoryOn univ |>.continuousOn ordConnected_univ)

private lemma hasDerivAt (hφ : s.IsPeriodicTrajectory φ T) (hF : ∀ t x, s.F t x () = f x)
    (hf : ∀ t, ContinuousAt f (φ t)) (t : ℝ) : HasDerivAt φ (f (φ t)) t := by
  have hv t : s.vectorField (fun _ => ()) t (φ t) = f (φ t) := hF t (φ t)
  have h := (hφ.isTrajectory.isTrajectoryOn univ).isIntegralCurveOn ordConnected_univ
    (by simp only [hv]
        exact fun t _ => ((hf t).comp hφ.continuous.continuousAt).continuousWithinAt)
  have := (h t (mem_univ t)).hasDerivAt univ_mem
  rwa [hv] at this

private lemma isCompact_range (hφ : s.IsPeriodicTrajectory φ T) : IsCompact (range φ) := by
  rw [← hφ.periodic.image_Icc hφ.period_pos 0]
  exact isCompact_Icc.image hφ.continuous

/-- A periodic trajectory passes through no equilibrium. -/
private lemma apply_ne_zero [FiniteDimensional ℝ E] (hφ : s.IsPeriodicTrajectory φ T)
    (hF : ∀ t x, s.F t x () = f x) (hf : ∀ t, ContDiffAt ℝ 1 f (φ t)) (t : ℝ) :
    f (φ t) ≠ 0 := by
  -- The constant curve at an equilibrium is a solution. By uniqueness, for a Lipschitz field `g`
  -- that agrees with `f` on the orbit, `φ` would be constant, so not injective on a period.
  intro h0
  obtain ⟨g, L, B, -, hg, -, hgf⟩ := exists_lipschitzWith_eqOn_of_contDiffAt hφ.isCompact_range
    (forall_mem_range.2 hf)
  have hgf' r : g (φ r) = f (φ r) := hgf (mem_range_self r)
  have hconst : φ = fun _ => φ t := ODE_solution_unique_univ (v := fun _ => g) (s := fun _ => univ)
    (t₀ := t) (fun _ => hg.lipschitzOnWith)
    (fun r => ⟨by rw [hgf']; exact hφ.hasDerivAt hF (fun r => (hf r).continuousAt) r, mem_univ _⟩)
    (fun r => ⟨by rw [hgf', h0]; exact hasDerivAt_const r _, mem_univ _⟩) rfl
  have hT := hφ.period_pos
  have : (0 : ℝ) = T / 2 := hφ.injOn ⟨le_rfl, hT⟩ ⟨by linarith, by linarith⟩ (by rw [hconst])
  linarith

/-- In the complex plane, a periodic trajectory is a simple closed curve. -/
private lemma isSimpleClosedCurve [FiniteDimensional ℝ E] (hφ : s.IsPeriodicTrajectory φ T)
    (hF : ∀ t x, s.F t x () = f x) (hf : ∀ t, ContDiffAt ℝ 1 f (φ t)) (e : E ≃L[ℝ] ℂ) :
    IsSimpleClosedCurve (fun t => e (φ t)) (fun t => e (f (φ t))) T where
  hasDerivAt t := e.hasFDerivAt.comp_hasDerivAt t
    (hφ.hasDerivAt hF (fun r => (hf r).continuousAt) t)
  continuous_velocity := e.continuous.comp (continuous_iff_continuousAt.2 fun t =>
    (hf t).continuousAt.comp hφ.continuous.continuousAt)
  velocity_ne_zero t := e.map_ne_zero_iff.2 (hφ.apply_ne_zero hF hf t)
  period_pos := hφ.period_pos
  periodic t := by simp only [hφ.periodic t]
  injOn := fun _ ha _ hb hab => hφ.injOn ha hb (e.injective hab)

end ContinuousSystem.IsPeriodicTrajectory

/-! ### Winding numbers -/

/-- The plane as the complex numbers. -/
private noncomputable def toComplex : ℝ² ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

private lemma toComplex_re (x : ℝ²) : (toComplex x).re = x 0 := by simp [toComplex]

private lemma toComplex_im (x : ℝ²) : (toComplex x).im = x 1 := by simp [toComplex]

private lemma toComplex_mem_range {φ : ℝ → ℝ²} {p : ℝ²} :
    toComplex p ∈ range (fun t => toComplex (φ t)) ↔ p ∈ range φ := by
  simp

/-- A point is inside a curve of the plane exactly when its image is inside the image curve. -/
private lemma toComplex_mem_enclosedBy_range {φ : ℝ → ℝ²} {p : ℝ²} :
    toComplex p ∈ enclosedBy (range fun t => toComplex (φ t)) ↔ p ∈ enclosedBy (range φ) := by
  rw [show range (fun t => toComplex (φ t)) = toComplex '' range φ from range_comp _ _]
  exact toComplex.toContinuousLinearEquiv.apply_mem_enclosedBy_image

/-- A field of the plane as a field on the complex numbers. -/
private noncomputable def complexField (f : ℝ² → ℝ²) (z : ℂ) : ℂ :=
  toComplex (f (toComplex.symm z))

private lemma complexField_apply (f : ℝ² → ℝ²) (x : ℝ²) :
    complexField f (toComplex x) = toComplex (f x) := by
  simp [complexField]

private lemma complexField_eq_zero {f : ℝ² → ℝ²} {z : ℂ} :
    complexField f z = 0 ↔ f (toComplex.symm z) = 0 := by
  simp [complexField]

private lemma contDiffAt_complexField {f : ℝ² → ℝ²} {x : ℝ²} (hf : ContDiffAt ℝ 1 f x) :
    ContDiffAt ℝ 1 (complexField f) (toComplex x) := by
  refine toComplex.contDiff.contDiffAt.comp _
    (ContDiffAt.comp _ ?_ toComplex.symm.contDiff.contDiffAt)
  simpa using hf

/-- A `C¹` field stays `C¹` in the complex plane. -/
private lemma contDiff_complexField {f : ℝ² → ℝ²} (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (complexField f) :=
  toComplex.contDiff.comp (hf.comp toComplex.symm.contDiff)

private lemma windingNumber_eq {γ : ℝ → ℝ²} {γ' : ℝ → ℂ} {a b : ℝ}
    (h : IsC1Curve (fun t => toComplex (γ t)) γ' a b) {p : ℝ²} (hp : ∀ t ∈ Icc a b, γ t ≠ p) :
    windingNumber γ a b p =
      (2 * Real.pi)⁻¹ * (windingIntegral (fun t => toComplex (γ t)) γ' a b (toComplex p)).im := by
  -- With `v = γ - p` seen as a complex number, the imaginary part of `v' / v` is
  -- `(v₁ v₂' - v₂ v₁') / ‖v‖²`, the angular velocity of `v`.
  have him_comm := Complex.imCLM.intervalIntegral_comp_comm
    ((h.sub_const (toComplex p)).intervalIntegrable_div
      fun t ht => sub_ne_zero.2 fun he => hp t ht (toComplex.injective he))
  simp only [Complex.imCLM_apply] at him_comm
  rw [windingNumber, windingIntegral, ← him_comm]
  congr 1
  refine intervalIntegral.integral_congr_Ioo_of_le h.le fun t ht => ?_
  have hd : HasDerivAt (fun t => γ t - p) (toComplex.symm (γ' t)) t := by
    have := toComplex.symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt t
      (h.hasDerivAt t ht)
    simpa [Function.comp_def] using this.sub_const p
  have hre : (toComplex.symm (γ' t)) 0 = (γ' t).re := by rw [← toComplex_re]; simp
  have him : (toComplex.symm (γ' t)) 1 = (γ' t).im := by rw [← toComplex_im]; simp
  simp only
  rw [hd.deriv, hre, him, ← map_sub, Complex.div_im, toComplex_re, toComplex_im,
    Complex.normSq_eq_norm_sq, toComplex.norm_map]
  ring

private lemma fieldIndex_eq {f : ℝ² → ℝ²} {γ : ℝ → ℝ²} {γ' : ℝ → ℂ} {a b : ℝ}
    (h : IsC1Curve (fun t => toComplex (γ t)) γ' a b)
    (hf : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 f (γ t)) (h0 : ∀ t ∈ Icc a b, f (γ t) ≠ 0) :
    fieldIndex f γ a b = (2 * Real.pi)⁻¹ *
      (windingIntegral (fun t => complexField f (toComplex (γ t)))
        (fun t => fderiv ℝ (complexField f) (toComplex (γ t)) (γ' t)) a b 0).im := by
  have hc := h.comp_contDiffAt (f := complexField f) fun t ht => contDiffAt_complexField (hf t ht)
  simp only [complexField_apply] at hc ⊢
  rw [fieldIndex, windingNumber_eq (γ := f ∘ γ) hc h0, map_zero]
  rfl

private lemma equilibriumIndex_eq {f : ℝ² → ℝ²} {p : ℝ²} {c : ℝ} (hf : ContDiffAt ℝ 1 f p)
    (hne : ∀ᶠ z in 𝓝[≠] p, f z ≠ 0)
    (h : ∀ᶠ r : ℝ in 𝓝[>] 0,
      (2 * Real.pi)⁻¹ * (circleIndexIntegral (complexField f) (toComplex p) r).im = c) :
    equilibriumIndex f p = c := by
  -- The index at `p` is the limit of the indices along small circles around `p`. For a small
  -- radius `r`, the field is `C¹` and nonzero on the circle, so its index there is the circle
  -- integral of the hypothesis, whose value is `c`.
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hf.eventually (by simp)).and (eventually_nhdsWithin_iff.1 hne))
  filter_upwards [h, Ioo_mem_nhdsGT hρ] with r hr hrρ
  -- the circle in the plane and in the complex numbers
  have hcirc θ : toComplex (p + r • !₂[Real.cos θ, Real.sin θ]) =
      circleMap (toComplex p) r θ := by
    apply Complex.ext
    · simp [toComplex_re, circleMap, Complex.exp_ofReal_mul_I_re]
    · simp [toComplex_im, circleMap, Complex.exp_ofReal_mul_I_im]
  have hdist θ : dist (p + r • !₂[Real.cos θ, Real.sin θ]) p = r := by
    rw [← toComplex.dist_map, hcirc]; simp [dist_eq_norm, abs_of_pos hrρ.1]
  have hgood θ := hball (p + r • !₂[Real.cos θ, Real.sin θ])
    (by rw [Metric.mem_ball, hdist]; exact hrρ.2)
  rw [fieldIndex_eq (γ' := fun θ => circleMap 0 r θ * Complex.I)
    (by simpa only [hcirc] using isC1Curve_circleMap (toComplex p) r)
    (fun θ _ => (hgood θ).1) fun θ _ => (hgood θ).2
      (dist_pos.1 ((hdist θ).symm ▸ hrρ.1))]
  simp only [hcirc]
  exact hr.symm

private lemma det_fderiv_complexField {f : ℝ² → ℝ²} {p : ℝ²} (hf : DifferentiableAt ℝ f p) :
    (fderiv ℝ (complexField f) (toComplex p)).det = (fderiv ℝ f p).det := by
  -- the two derivatives are conjugate by `toComplex`
  have h : HasFDerivAt (complexField f) ((toComplex : ℝ² →L[ℝ] ℂ).comp
      ((fderiv ℝ f p).comp (toComplex.symm : ℂ →L[ℝ] ℝ²))) (toComplex p) := by
    refine toComplex.toContinuousLinearEquiv.hasFDerivAt.comp _ (HasFDerivAt.comp _ ?_
      toComplex.symm.toContinuousLinearEquiv.hasFDerivAt)
    simpa using hf.hasFDerivAt
  rw [h.fderiv]
  exact LinearMap.det_conj _ toComplex.toLinearEquiv

/-- A zero where the derivative is invertible is isolated. -/
private lemma eventually_ne_zero_of_det_ne_zero {f : ℝ² → ℝ²} {p : ℝ²}
    (hf : DifferentiableAt ℝ f p) (hdet : (fderiv ℝ f p).det ≠ 0) : ∀ᶠ z in 𝓝[≠] p, f z ≠ 0 :=
  hf.hasFDerivAt.eventually_ne
    ⟨_, ((fderiv ℝ f p).toContinuousLinearEquivOfDetNeZero hdet).antilipschitzWith⟩

namespace ContinuousSystem.IsPeriodicTrajectory

variable {Y : Type*} {s : ContinuousSystem ℝ² Unit Y} {f : ℝ² → ℝ²} {φ : ℝ → ℝ²} {T : ℝ}

/-- A periodic trajectory winds once around the points inside it, not at all around the others, and
the field turns once along it the same way. -/
private lemma exists_orientation (hφ : s.IsPeriodicTrajectory φ T) (hF : ∀ t x, s.F t x () = f x)
    (hf : ContDiff ℝ 1 f) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      (∀ p ∉ range φ, windingNumber φ 0 T p = (enclosedBy (range φ)).indicator (fun _ => σ) p) ∧
      fieldIndex f φ 0 T = σ := by
  -- In the complex plane `φ` is a simple closed curve with velocity `f (φ t)`. For such a curve
  -- the winding integrals around points and the turning of the velocity are known; divide them
  -- by `2 π`.
  have hc := hφ.isSimpleClosedCurve hF (fun t => hf.contDiffAt) toComplex.toContinuousLinearEquiv
  obtain ⟨σ, hσ, hw, hturn⟩ := hc.exists_orientation
  simp only [LinearIsometryEquiv.coe_toContinuousLinearEquiv] at hc hw hturn
  have hπ := Real.pi_ne_zero
  refine ⟨σ, hσ, fun p hp => ?_, ?_⟩
  · -- the winding number around a point off the orbit
    rw [windingNumber_eq hc.isC1Curve fun t _ he => hp ⟨t, he⟩, hw _ (toComplex_mem_range.not.2 hp)]
    by_cases h : p ∈ enclosedBy (range φ)
    · rw [indicator_of_mem (toComplex_mem_enclosedBy_range.2 h), indicator_of_mem h]
      field_simp
    · rw [indicator_of_notMem (toComplex_mem_enclosedBy_range.not.2 h), indicator_of_notMem h,
        mul_zero]
  · -- the index of the field along the orbit is the turning number of the velocity
    have hfield := contDiff_complexField hf
    let acceleration : ℝ → ℂ := fun t =>
      fderiv ℝ (complexField f) (toComplex (φ t)) (toComplex (f (φ t)))
    have hacc t : HasDerivAt (fun t => toComplex (f (φ t))) (acceleration t) t := by
      simpa only [Function.comp_def, complexField_apply] using
        (hfield.differentiable one_ne_zero (toComplex (φ t))).hasFDerivAt.comp_hasDerivAt t
          (hc.hasDerivAt t)
    have hacc_cont : Continuous acceleration :=
      ((hfield.continuous_fderiv one_ne_zero).comp hc.continuous).clm_apply hc.continuous_velocity
    rw [fieldIndex_eq hc.isC1Curve (fun t _ => hf.contDiffAt)
      fun t _ => hφ.apply_ne_zero hF (fun t => hf.contDiffAt) t]
    simp only [windingIntegral, sub_zero, complexField_apply]
    rw [hturn acceleration hacc hacc_cont]
    field_simp

/-- A periodic orbit together with its inside is compact. -/
private lemma isCompact_range_union_enclosedBy (hφ : s.IsPeriodicTrajectory φ T)
    (hF : ∀ t x, s.F t x () = f x) (hf : ContDiff ℝ 1 f) :
    IsCompact (range φ ∪ enclosedBy (range φ)) := by
  convert toComplex.toHomeomorph.isCompact_preimage.2 (hφ.isSimpleClosedCurve hF
    (fun t => hf.contDiffAt)
    toComplex.toContinuousLinearEquiv).isCompact_range_union_enclosedBy using 1
  ext p
  exact or_congr toComplex_mem_range.symm toComplex_mem_enclosedBy_range.symm

end ContinuousSystem.IsPeriodicTrajectory
