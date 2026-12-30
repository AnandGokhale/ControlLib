/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import ControlLib.LinearSystems.Discrete
public import ControlLib.LinearSystems.Solutions.CtsLTV
public import ControlLib.Norms.LogNorm
public import ControlLib.Analysis.DiniDeriv
public import Architect

/-!
# Log-norm bounds on the solutions of linear systems

For `ẋ = A(t) x` on a normed space, the log norm bounds the growth of every solution:

* `ContinuousLTV.diniDerivRight_norm_le` — along a trajectory of `ẋ = A(t) x + B(t) u(t)`,
  `D⁺‖x(t)‖ ≤ μ(A(t)) ‖x(t)‖ + ‖B(t) u(t)‖` at every time; `deriv_log_norm_le_logNorm`, its
  zero-input form `d/dt log ‖x(t)‖ ≤ μ(A(t))`.

* `ContinuousLTV.norm_stateTransition_le`, `ContinuousLTV.le_norm_stateTransition` — Coppel's
  inequalities, `exp (-∫_{t₀}^t μ(-A(τ)) dτ) ≤ ‖Φ(t, t₀)‖ ≤ exp (∫_{t₀}^t μ(A(τ)) dτ)` for
  `t₀ ≤ t`.
* `ContinuousLTV.norm_forcedResponse_le` — the forced response from `x₀`,
  `‖x(t)‖ ≤ e^{∫_{t₀}^t μ(A)} ‖x₀‖ + ∫_{t₀}^t e^{∫_τ^t μ(A)} ‖B(τ) u(τ)‖ dτ`.
* `ContinuousLTV.norm_stateTransition_le_of_const`,
  `ContinuousLTV.norm_forcedResponse_le_of_const` — for a constant `A`:
  `‖Φ(t, t₀)‖ ≤ e^{μ(A)(t - t₀)}`, and, when `μ(A) < 0` and `‖B(τ) u(τ)‖ ≤ β`,
  `‖x(t)‖ ≤ e^{μ(A)(t - t₀)} ‖x₀‖ + β / (-μ(A))`; `limsup_norm_trajectory_le_of_const`,
  `limsup ‖x‖ ≤ limsup ‖B u‖ / (-μ(A))`.

For `x(k+1) = A x(k) + B u(k)` on `𝕜ⁿ` with a norm `N`, the induced norm `N.opNorm A` plays the
same role (`DiscreteLTI.norm_trajectory_succ_le`, `norm_trajectory_le`,
`norm_trajectory_le_of_norm_input_le`, `limsup_norm_trajectory_le`).

References: F. Bullo, *Contraction Theory for Dynamical Systems* (ed. 1.0, 2022), Section 2.4;
W. A. Coppel, *Stability and Asymptotic Behavior of Differential Equations* (1965), Chapter III.
-/

@[expose] public section

open Set Real MeasureTheory Filter
open scoped LogNorm

namespace LinearSystems

namespace ContinuousLTV

variable {E U Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

omit [CompleteSpace E] in
/-- The log norm of an integrable family of operators is integrable: `|μ(A)| ≤ ‖A‖`. -/
@[blueprint "lem:intervalIntegrable-logNorm"
  (title := "The log norm of an integrable family of operators is integrable")
  (latexEnv := "lemma")
  (statement := /-- If the bounded linear operators $A(t)$ are integrable in $t$ between $a$ and
    $b$, so is $t \mapsto \mu(A(t))$ (\cref{def:logNorm}). -/)
  (proof := /-- $\mu$ is continuous and $|\mu(A)| \le \|A\|$. -/)]
lemma _root_.IntervalIntegrable.logNorm {A : ℝ → E →L[ℝ] E} {a b : ℝ}
    (hA : IntervalIntegrable A volume a b) : IntervalIntegrable (fun t => μ (A t)) volume a b := by
  have hle (T : E →L[ℝ] E) : ‖μ T‖ ≤ ‖T‖ := by
    rcases subsingleton_or_nontrivial E with hE | hE
    · simp [Subsingleton.elim T 0]
    simpa using lipschitzWith_logNorm.dist_le_mul T 0
  exact ⟨hA.1.norm.mono' (continuous_logNorm.comp_aestronglyMeasurable hA.1.1)
      (ae_of_all _ fun _ => hle _),
    hA.2.norm.mono' (continuous_logNorm.comp_aestronglyMeasurable hA.2.1)
      (ae_of_all _ fun _ => hle _)⟩

/-- **Coppel's inequality**: `‖Φ(t, t₀)‖ ≤ exp (∫_{t₀}^t μ(A(τ)) dτ)` for `t₀ ≤ t`. -/
@[blueprint "thm:continuousLTV-norm-stateTransition-le"
  (title := "Coppel's inequality")
  (statement := /-- For $t_0 \le t$ and $A$ integrable on $[t_0, t]$, the state transition operator
    (\cref{def:continuousLTV-stateTransition}) satisfies
    \[ \|\Phi(t, t_0)\| \le \exp\Bigl( \int_{t_0}^{t} \mu(A(\tau)) \, d\tau \Bigr), \]
    for the log norm (\cref{def:logNorm}) of any norm on the state space.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~1.0),
    Section 2.4. -/)
  (proof := /-- Let $x(r) = \Phi(r, t_0) x_0$, which is absolutely continuous with
    $\dot x = A x$ almost everywhere (\cref{thm:isTrajectoryOn-homogeneousResponse}).  By Lumer's
    inequality (\cref{thm:regularPairing-pairing-le-logNorm}),
    $\pair{A x}{x} \le \mu(A) \|x\|^2$, so the exponential bound from a pairing bound
    (\cref{thm:norm-le-exp-integral-of-pairing-le}) gives
    $\|x(t)\| \le e^{\int_{t_0}^t \mu(A)} \|x_0\|$. -/)]
theorem norm_stateTransition_le (s : ContinuousLTV E U Y) {t₀ t : ℝ}
    (hA : IntervalIntegrable s.A volume t₀ t) (ht : t₀ ≤ t) :
    ‖s.stateTransition t t₀‖ ≤ exp (∫ τ in t₀..t, μ (s.A τ)) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (exp_pos _).le fun x₀ => ?_
  have hx := s.isTrajectoryOn_homogeneousResponse ordConnected_uIcc hA.locallyIntegrableOn_uIcc
    left_mem_uIcc x₀
  -- the exponential bound for `x(r) = Φ(r, t₀) x₀`, whose pairing with `A x` is bounded by Lumer
  simpa using (RegularPairing.ofNorm E).norm_le_exp_integral_of_pairing_le
    (w := fun r => s.A r (s.stateTransition r t₀ x₀)) hA.logNorm
    (hx.absolutelyContinuousOnInterval subset_rfl)
    (by
      filter_upwards [hx.ae_hasDerivAt] with r hr hr_mem
      simpa using hr (by rwa [uIcc_of_le ht, interior_Icc]))
    (ae_of_all _ fun r _ => (RegularPairing.ofNorm E).pairing_le_logNorm (s.A r) _) t
    (right_mem_Icc.2 ht)

/-- **Coppel's lower inequality**: `exp (-∫_{t₀}^t μ(-A(τ)) dτ) ≤ ‖Φ(t, t₀)‖` for `t₀ ≤ t`. -/
@[blueprint "thm:continuousLTV-le-norm-stateTransition"
  (title := "Coppel's lower inequality")
  (statement := /-- For $t_0 \le t$, $A$ integrable on $[t_0, t]$ and a nonzero state space,
    \[ \exp\Bigl( -\int_{t_0}^{t} \mu(-A(\tau)) \, d\tau \Bigr) \le \|\Phi(t, t_0)\|. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~1.0),
    Section 2.4. -/)
  (proof := /-- Let $x(r) = \Phi(r, t_0) x_0$.  Run backward in time
    (\cref{lem:isIntegralSolution-reflect}), $y(r) = x(t_0 + t - r)$ is a trajectory of
    $\dot y = -A(t_0 + t - r)\,y$ from $x(t)$ to $x_0$, so
    \cref{thm:continuousLTV-norm-stateTransition-le} gives
    $\|x_0\| \le e^{\int_{t_0}^t \mu(-A)} \|x(t)\|$. -/)]
theorem le_norm_stateTransition [Nontrivial E] (s : ContinuousLTV E U Y) {t₀ t : ℝ}
    (hA : IntervalIntegrable s.A volume t₀ t) (ht : t₀ ≤ t) :
    exp (-∫ τ in t₀..t, μ (-s.A τ)) ≤ ‖s.stateTransition t t₀‖ := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
  have hx := s.isTrajectoryOn_homogeneousResponse ordConnected_uIcc hA.locallyIntegrableOn_uIcc
    left_mem_uIcc x₀
  -- run backward, `y(r) = Φ(t + t₀ - r, t₀) x₀` is a trajectory of `ẏ = -A(t + t₀ - r) y`
  set s' : ContinuousLTV E U Y := { s with A := fun r => -s.A (t + t₀ - r) }
  have hA' : IntervalIntegrable s'.A volume t₀ t := by
    simpa [s'] using! (hA.symm.comp_sub_left (t + t₀)).neg
  have hy : (s'.forcedBy 0).IsTrajectoryOn
      (fun r => s.stateTransition (t + t₀ - r) t₀ x₀) (Icc t₀ t) :=
    (ContinuousSystem.isTrajectoryOn_Icc_iff_isIntegralSolution ht).2 <| by
      simpa [s', IsIntegralSolution] using
        (hx.isIntegralSolution (uIcc_comm t₀ t ▸ subset_rfl : uIcc t t₀ ⊆ uIcc t₀ t)).reflect
  -- so `‖x₀‖ ≤ e^{∫ μ(-A)} ‖Φ(t, t₀) x₀‖`
  have h_back := s'.eq_homogeneousResponse_of_isTrajectoryOn ordConnected_Icc
    (uIcc_of_le ht ▸ hA'.locallyIntegrableOn_uIcc) hy (left_mem_Icc.2 ht) (right_mem_Icc.2 ht)
  have h_int : ∫ τ in t₀..t, μ (s'.A τ) = ∫ τ in t₀..t, μ (-s.A τ) := by
    simpa [s'] using intervalIntegral.integral_comp_sub_left (fun τ => μ (-s.A τ)) (t + t₀)
      (a := t₀) (b := t)
  simp only [add_sub_cancel_left, add_sub_cancel_right, stateTransition_self] at h_back
  have hle : ‖x₀‖ ≤ exp (∫ τ in t₀..t, μ (-s.A τ)) * (‖s.stateTransition t t₀‖ * ‖x₀‖) :=
    calc ‖x₀‖ = ‖s'.stateTransition t t₀ (s.stateTransition t t₀ x₀)‖ := congrArg _ h_back
      _ ≤ ‖s'.stateTransition t t₀‖ * ‖s.stateTransition t t₀ x₀‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ _ := by
        gcongr
        · exact h_int ▸ s'.norm_stateTransition_le hA' ht
        · exact ContinuousLinearMap.le_opNorm _ _
  rw [exp_neg, inv_le_iff_one_le_mul₀' (exp_pos _)]
  exact le_of_mul_le_mul_right (by simpa [mul_assoc] using hle) (norm_pos_iff.2 hx₀)

/-- **The forced response under a log-norm bound**:
`‖x(t)‖ ≤ e^{∫_{t₀}^t μ(A)} ‖x₀‖ + ∫_{t₀}^t e^{∫_τ^t μ(A)} ‖B(τ) u(τ)‖ dτ` for `t₀ ≤ t`. -/
@[blueprint "thm:continuousLTV-norm-forcedResponse-le"
  (title := "Log-norm bound on the forced response")
  (statement := /-- For $t_0 \le t$ and $A$ and $B u$ integrable on $[t_0, t]$, the forced response
    (\cref{def:forcedResponse}) from $x_0$ satisfies
    \[ \|x(t)\| \le e^{\int_{t_0}^t \mu(A)} \|x_0\|
      + \int_{t_0}^t e^{\int_\tau^t \mu(A)} \|B(\tau) u(\tau)\| \, d\tau. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~1.0),
    Section 2.4. -/)
  (proof := /-- The variation-of-constants formula and
    \cref{thm:continuousLTV-norm-stateTransition-le} for $\Phi(t, t_0)$ and each
    $\Phi(t, \tau)$. -/)]
theorem norm_forcedResponse_le (s : ContinuousLTV E U Y) {u : ℝ → U} {t₀ t : ℝ}
    (hA : IntervalIntegrable s.A volume t₀ t)
    (hBu : IntervalIntegrable (fun τ => s.B τ (u τ)) volume t₀ t) (ht : t₀ ≤ t) (x₀ : E) :
    ‖s.forcedResponse u t₀ x₀ t‖ ≤ exp (∫ τ in t₀..t, μ (s.A τ)) * ‖x₀‖ +
      ∫ τ in t₀..t, exp (∫ σ in τ..t, μ (s.A σ)) * ‖s.B τ (u τ)‖ := by
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact ((s.stateTransition t t₀).le_opNorm x₀).trans
      (mul_le_mul_of_nonneg_right (s.norm_stateTransition_le hA ht) (norm_nonneg _))
  · refine intervalIntegral.norm_integral_le_of_norm_le ht (ae_of_all _ fun τ hτ => ?_)
      (hBu.norm.continuousOn_mul (intervalIntegral.continuousOn_primitive_interval_left
        ((intervalIntegrable_iff' (by simp)).1 hA.logNorm)).rexp)
    have hAτ : IntervalIntegrable s.A volume τ t :=
      hA.mono_set (uIcc_subset_uIcc_right (Icc_subset_uIcc (Ioc_subset_Icc_self hτ)))
    exact ((s.stateTransition t τ).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (s.norm_stateTransition_le hAτ hτ.2) (norm_nonneg _))

/-- **Coppel's inequality for a constant `A`**: `‖Φ(t, t₀)‖ ≤ e^{μ(A)(t - t₀)}` for `t₀ ≤ t`. -/
theorem norm_stateTransition_le_of_const (s : ContinuousLTV E U Y) {A : E →L[ℝ] E}
    (hA : ∀ τ, s.A τ = A) {t₀ t : ℝ} (ht : t₀ ≤ t) :
    ‖s.stateTransition t t₀‖ ≤ exp (μ A * (t - t₀)) := by
  have h := s.norm_stateTransition_le (t₀ := t₀) (t := t)
    (by simp [funext hA]) ht
  simpa [hA, mul_comm] using h

/-- **The forced response for a constant `A` with `μ(A) < 0`**: if `‖B(τ) u(τ)‖ ≤ β` on
`[t₀, t]`, then `‖x(t)‖ ≤ e^{μ(A)(t - t₀)} ‖x₀‖ + β / (-μ(A))`. -/
@[blueprint "thm:continuousLTV-norm-forcedResponse-le-of-const"
  (title := "Input-to-state bound for a contracting linear system")
  (statement := /-- For a constant $A$ with $\mu(A) < 0$, $B u$ integrable on $[t_0, t]$, and
    $\|B(\tau) u(\tau)\| \le \beta$ on $[t_0, t]$, the forced response from $x_0$ satisfies
    \[ \|x(t)\| \le e^{\mu(A)(t - t_0)} \|x_0\| + \frac{\beta}{-\mu(A)}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~1.0),
    Section 2.4. -/)
  (proof := /-- \cref{thm:continuousLTV-norm-forcedResponse-le}, with
    $\int_{t_0}^t e^{\mu(A)(t - \tau)} \beta \, d\tau
      = \beta \, \frac{1 - e^{\mu(A)(t - t_0)}}{-\mu(A)} \le \frac{\beta}{-\mu(A)}$. -/)]
theorem norm_forcedResponse_le_of_const (s : ContinuousLTV E U Y) {A : E →L[ℝ] E}
    (hA : ∀ τ, s.A τ = A) (hμ : μ A < 0) {u : ℝ → U} {β : ℝ} {t₀ t : ℝ}
    (hBu : IntervalIntegrable (fun τ => s.B τ (u τ)) volume t₀ t) (ht : t₀ ≤ t)
    (hβ : ∀ τ ∈ Icc t₀ t, ‖s.B τ (u τ)‖ ≤ β) (x₀ : E) :
    ‖s.forcedResponse u t₀ x₀ t‖ ≤ exp (μ A * (t - t₀)) * ‖x₀‖ + β / (-μ A) := by
  have h := s.norm_forcedResponse_le (by simp [funext hA]) hBu ht x₀
  simp only [hA, intervalIntegral.integral_const, smul_eq_mul] at h
  refine h.trans (add_le_add (by rw [mul_comm (t - t₀)]) ?_)
  -- `∫_{t₀}^t e^{μ (t - τ)} ‖B u‖ ≤ β ∫_{t₀}^t e^{μ (t - τ)} = β (1 - e^{μ (t - t₀)}) / (-μ)`
  have hint : ∫ τ in t₀..t, exp ((t - τ) * μ A) = (1 - exp ((t - t₀) * μ A)) / (-μ A) := by
    have hd (τ : ℝ) : HasDerivAt (fun τ => exp ((t - τ) * μ A) / (-μ A))
        (exp ((t - τ) * μ A)) τ := by
      have hne : μ A ≠ 0 := hμ.ne
      have := (((hasDerivAt_id' τ).const_sub t).mul_const (μ A)).exp.div_const (-μ A)
      convert this using 1
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hd τ)
      ((by fun_prop : Continuous fun τ => exp ((t - τ) * μ A)).intervalIntegrable _ _)]
    simp only [sub_self, zero_mul, exp_zero]
    ring
  have hβ0 : 0 ≤ β := (norm_nonneg _).trans (hβ t₀ (left_mem_Icc.2 ht))
  calc ∫ τ in t₀..t, exp ((t - τ) * μ A) * ‖s.B τ (u τ)‖
      ≤ ∫ τ in t₀..t, exp ((t - τ) * μ A) * β := by
        refine intervalIntegral.integral_mono_on ht
          (hBu.norm.continuousOn_mul (by fun_prop))
          ((by fun_prop : Continuous fun τ => exp ((t - τ) * μ A) * β).intervalIntegrable _ _)
          fun τ hτ => mul_le_mul_of_nonneg_left (hβ τ hτ) (exp_pos _).le
    _ = β * ((1 - exp ((t - t₀) * μ A)) / (-μ A)) := by
        rw [intervalIntegral.integral_mul_const, hint, mul_comm]
    _ ≤ β / (-μ A) := by
        rw [mul_div_assoc', div_le_div_iff_of_pos_right (neg_pos.2 hμ)]
        nlinarith [exp_pos ((t - t₀) * μ A)]

/-- **The log norm bounds the Dini derivative of the norm** along a trajectory of
`ẋ = A(t) x + B(t) u(t)`: `D⁺‖x(t)‖ ≤ μ(A(t)) ‖x(t)‖ + ‖B(t) u(t)‖` at every `t ≥ t₀` at which `A`
and `B u` are continuous, including the times where `‖x‖` is not differentiable.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 3.14. -/
@[blueprint "ctds:lemma:continuous-time-bounds:i"
  (title := "Dini derivative of the norm along a linear system")
  (statement := /-- Let $x$ be a trajectory of $\dot x = A(t) x + B(t) u(t)$ on $[t_0, \infty)$
    (\cref{def:continuousLTV-forcedBy}).  Then, at every $t \ge t_0$ at which $A$ and
    $t \mapsto B(t)\,u(t)$ are continuous within $[t_0, \infty)$, the upper right Dini
    derivative (\cref{def:diniDerivRight}) of $\|x\|$ satisfies
    \[ D^{+}\|x(t)\| \le \mu(A(t))\, \|x(t)\| + \|B(t)\,u(t)\|, \]
    for the log norm (\cref{def:logNorm}) of any norm on the state space.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~3.14. -/)
  (proof := /-- By \cref{lem:continuousSystem-isTrajectoryOn-hasDerivWithinAt}, the trajectory is
    differentiable from the right at $t$ with
    $\dot x(t) = A(t) x(t) + B(t) u(t)$, so $r(h) = x(t+h) - x(t) - h \dot x(t)$ satisfies
    $\|r(h)\| = o(h)$.  By the triangle inequality and the definition of the induced norm,
    \[ \frac{\|x(t+h)\| - \|x(t)\|}{h}
      \le \frac{\|I + h A(t)\| - 1}{h} \|x(t)\| + \|B(t)\,u(t)\| + \frac{\|r(h)\|}{h}, \]
    and the $\limsup$ as $h \to 0^+$ of the right-hand side is
    $\mu(A(t)) \|x(t)\| + \|B(t)\,u(t)\|$ by the definition of the log norm. -/)]
theorem diniDerivRight_norm_le (s : ContinuousLTV E U Y) {u : ℝ → U} {x : ℝ → E} {t₀ : ℝ}
    (hx : (s.forcedBy u).IsTrajectoryOn x (Ici t₀))
    {t : ℝ} (ht : t₀ ≤ t)
    (hA : ContinuousWithinAt s.A (Ici t₀) t)
    (hBu : ContinuousWithinAt (fun τ => s.B τ (u τ)) (Ici t₀) t) :
    D⁺ (fun τ => ‖x τ‖) t ≤ ((μ (s.A t) * ‖x t‖ + ‖s.B t (u t)‖ : ℝ) : EReal) := by
  set v := s.A t (x t) + s.B t (u t)
  -- the trajectory has right derivative `v = A(t) x(t) + B(t) u(t)` at `t`
  have hv : HasDerivWithinAt x v (Ici t) t :=
    (IsTrajectoryOn.hasDerivWithinAt hx ordConnected_Ici ht hA hBu).mono (Ici_subset_Ici.2 ht)
  -- `(‖I + h A(t)‖ - ‖I‖) / h → μ(A(t))` as `h → 0⁺`: the definition of the log norm
  have hμ : Tendsto (fun h : ℝ => h⁻¹ * (‖(1 : E →L[ℝ] E) + h • s.A t‖ - ‖(1 : E →L[ℝ] E)‖))
      (nhdsWithin 0 (Ioi 0)) (nhds (μ (s.A t))) := by
    simpa using (hasDerivWithinAt_Ioi_iff_Ici.1
      (hasDerivWithinAt_norm_one_add_smul (s.A t))).tendsto_slope_zero_right
  rw [diniDerivRight_le_iff]
  intro ε hε
  have hlim := ((hμ.mul_const ‖x t‖).add_const ‖s.B t (u t)‖).add
    (tendsto_iff_norm_sub_tendsto_zero.1 hv.tendsto_slope_zero_right)
  filter_upwards [hlim.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε)), self_mem_nhdsWithin]
    with h hh (hpos : 0 < h)
  -- `x(t + h) = (I + h A(t)) x(t) + h B(t) u(t) + h r(h)`, where `r(h) → 0`
  set r := h⁻¹ • (x (t + h) - x t) - v
  have hdecomp : x (t + h) =
      ((1 : E →L[ℝ] E) + h • s.A t) (x t) + h • s.B t (u t) + h • r := by
    simp only [r, v, smul_sub, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul, add_apply,
      one_apply_eq_self, smul_apply, smul_add]
    abel
  -- so `‖x(t + h)‖ ≤ ‖I + h A(t)‖ ‖x(t)‖ + h ‖B(t) u(t)‖ + h ‖r(h)‖`, and `‖I‖ ≤ 1`
  have hnorm : ‖x (t + h)‖ ≤
      ‖(1 : E →L[ℝ] E) + h • s.A t‖ * ‖x t‖ + h * ‖s.B t (u t)‖ + h * ‖r‖ := by
    conv_lhs => rw [hdecomp]
    refine norm_add₃_le.trans (add_le_add_three (ContinuousLinearMap.le_opNorm _ _) ?_ ?_) <;>
      rw [norm_smul, Real.norm_of_nonneg hpos.le]
  have hone : ‖(1 : E →L[ℝ] E)‖ * ‖x t‖ ≤ ‖x t‖ :=
    mul_le_of_le_one_left (norm_nonneg _) ContinuousLinearMap.norm_id_le
  rw [div_le_iff₀ hpos]
  calc ‖x (t + h)‖ - ‖x t‖
      ≤ h * (h⁻¹ * (‖(1 : E →L[ℝ] E) + h • s.A t‖ - ‖(1 : E →L[ℝ] E)‖) * ‖x t‖ +
          ‖s.B t (u t)‖ + ‖r‖) := by
        rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
        linarith
    _ ≤ (μ (s.A t) * ‖x t‖ + ‖s.B t (u t)‖ + ε) * h := by
        rw [mul_comm _ h]
        exact (mul_lt_mul_of_pos_left (by simpa using hh) hpos).le

/-- **The log norm bounds the logarithmic derivative of the norm**: along a trajectory of
`ẋ = A(t) x`, at every time where `x(t) ≠ 0`, `A` is continuous and `‖x‖` is differentiable,
`d/dt log ‖x(t)‖ ≤ μ(A(t))`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 3.4.2. -/
@[blueprint "ctds:lemma:continuous-time-bounds:log-derivative"
  (title := "Growth rate of the logarithm of the norm")
  (statement := /-- Let $x$ be a trajectory of $\dot x = A(t) x$ on $[t_0, \infty)$
    (\cref{def:continuousLTV-forcedBy}).  At every $t \ge t_0$ at which $A$ is continuous,
    $x(t) \neq 0$ and $\tau \mapsto \|x(\tau)\|$ is differentiable,
    \[ \frac{d}{dt} \log \|x(t)\| \le \mu(A(t)). \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~3.4.2. -/)
  (proof := /-- Where $\|x\|$ is differentiable its derivative is its upper right Dini
    derivative, at most $\mu(A(t)) \|x(t)\|$ by \cref{ctds:lemma:continuous-time-bounds:i} with
    zero input; divide by $\|x(t)\| > 0$, since
    $\frac{d}{dt} \log \|x(t)\| = \frac{1}{\|x(t)\|} \frac{d}{dt} \|x(t)\|$. -/)]
theorem deriv_log_norm_le_logNorm (s : ContinuousLTV E U Y) {x : ℝ → E} {t₀ : ℝ}
    (hx : (s.forcedBy 0).IsTrajectoryOn x (Ici t₀))
    {t : ℝ} (ht : t₀ ≤ t)
    (hA : ContinuousWithinAt s.A (Ici t₀) t)
    (hxt : x t ≠ 0)
    (hdiff : DifferentiableAt ℝ (fun τ => ‖x τ‖) t) :
    deriv (fun τ => log ‖x τ‖) t ≤ μ (s.A t) := by
  have hderiv := hdiff.hasDerivAt
  -- `D⁺‖x(t)‖ ≤ μ(A(t)) ‖x(t)‖` with zero input, and `D⁺‖x(t)‖` is the derivative of `‖x‖`
  have hle := s.diniDerivRight_norm_le hx ht hA (by simpa using continuousWithinAt_const)
  simp only [hderiv.diniDeriv_eq.1, Pi.zero_apply, map_zero, norm_zero, add_zero,
    EReal.coe_le_coe_iff] at hle
  -- `d/dt log ‖x(t)‖ = (d/dt ‖x(t)‖) / ‖x(t)‖`
  rw [(hderiv.log (norm_ne_zero_iff.2 hxt)).deriv, div_le_iff₀ (norm_pos_iff.2 hxt)]
  exact hle

/-- **The asymptotic bound for a constant `A` with `μ(A) < 0`**: along a trajectory of
`ẋ = A x + B(t) u(t)` with a bounded input term, `limsup ‖x‖ ≤ limsup ‖B u‖ / (-μ(A))`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 3.14. -/
@[blueprint "ctds:lemma:continuous-time-bounds:iv:limsup"
  (title := "Asymptotic bound for a contracting linear system")
  (statement := /-- Let $A$ be constant with $\mu(A) < 0$ (\cref{def:logNorm}), let
    $\|B(t)\,u(t)\|$ be bounded above as $t \to +\infty$, and let
    $x$ be a trajectory of $\dot x = A x + B(t) u(t)$ on $[t_0, \infty)$
    (\cref{def:continuousLTV-forcedBy}).  Then
    \[ \limsup_{t \to +\infty} \|x(t)\| \le -\frac{1}{\mu(A)}
      \limsup_{t \to +\infty} \|B(t)\,u(t)\|. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~3.14. -/)
  (proof := /-- Let $L = \limsup_{t} \|B(t)\,u(t)\|$ and $c > L$, and pick $T \ge t_0$ with
    $\|B(\tau)\,u(\tau)\| \le c$ for all $\tau \ge T$.  On $[T, \infty)$ the trajectory is the
    forced response from $x(T)$ (\cref{thm:eq-forcedResponse-of-isTrajectoryOn}), so the
    input-to-state bound (\cref{thm:continuousLTV-norm-forcedResponse-le-of-const}) from time $T$
    with $\beta = c$ gives, for $t \ge T$,
    \[ \|x(t)\| \le e^{\mu(A)(t - T)} \|x(T)\| + \frac{c}{-\mu(A)}. \]
    The first term tends to $0$ as $t \to +\infty$, so
    $\limsup_{t} \|x(t)\| \le c/(-\mu(A))$; let $c \to L^+$. -/)]
theorem limsup_norm_trajectory_le_of_const (s : ContinuousLTV E U Y) {A : E →L[ℝ] E}
    (hA : ∀ τ, s.A τ = A)
    (hμ : μ A < 0)
    {u : ℝ → U}
    (hBu_bdd : IsBoundedUnder (· ≤ ·) atTop fun τ => ‖s.B τ (u τ)‖)
    {x : ℝ → E} {t₀ : ℝ}
    (hx : (s.forcedBy u).IsTrajectoryOn x (Ici t₀)) :
    limsup (fun t => ‖x t‖) atTop ≤ limsup (fun t => ‖s.B t (u t)‖) atTop / (-μ A) := by
  have hA_int : LocallyIntegrableOn s.A (Ici t₀) := funext hA ▸ locallyIntegrableOn_const A
  have hrate : 0 < -μ A := neg_pos.2 hμ
  rw [le_div_iff₀ hrate]
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  -- past some `T ≥ t₀`, `‖B u‖ ≤ c`; restarted at `T`, the input-to-state bound gives
  -- `‖x(t)‖ ≤ e^{μ(A)(t - T)} ‖x(T)‖ + c / (-μ(A))`, whose right side tends to `c / (-μ(A))`
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (eventually_lt_of_limsup_lt hc hBu_bdd)
  set T := max T₁ t₀
  have hlim : Tendsto (fun t => exp (μ A * (t - T)) * ‖x T‖ + c / (-μ A)) atTop
      (nhds (c / (-μ A))) := by
    simpa [sub_eq_add_neg] using ((tendsto_exp_atBot.comp
      ((tendsto_atTop_add_const_right _ (-T) tendsto_id).const_mul_atTop_of_neg hμ)).mul_const
        ‖x T‖).add_const (c / (-μ A))
  rw [← le_div_iff₀ hrate, ← hlim.limsup_eq]
  refine limsup_le_limsup ?_ (isCoboundedUnder_le_of_le atTop fun t => norm_nonneg _)
    hlim.isBoundedUnder_le
  filter_upwards [eventually_ge_atTop T] with t ht
  have hT : t₀ ≤ T := le_max_right _ _
  rw [s.eq_forcedResponse_of_isTrajectoryOn ordConnected_Ici hA_int hx hT (hT.trans ht)]
  exact s.norm_forcedResponse_le_of_const hA hμ
    (IsTrajectoryOn.intervalIntegrable_input ordConnected_Ici hA_int hx hT (hT.trans ht)) ht
    (fun τ hτ => (hT₁ τ ((le_max_left _ _).trans hτ.1)).le) (x T)

end ContinuousLTV

/-! ## Discrete time: the induced norm

For `x(k+1) = A x(k) + B u(k)` on `𝕜ⁿ` carrying a norm `N`, the induced norm `N.opNorm A` bounds
each step, and the scalar recursion `N (x (k+1)) ≤ N.opNorm A * N (x k) + N (B u(k))` gives the
trajectory and asymptotic bounds (`discrete_gronwall_limsup`, `discrete_gronwall_sup`). -/

namespace DiscreteLTI

open Matrix

variable {X U Y 𝕜 : Type*} [Fintype X] [DecidableEq X] [Fintype U] [RCLike 𝕜]

/-- **One step of a discrete-time linear system**: `‖x(k+1)‖ ≤ ‖A‖ ‖x(k)‖ + ‖B u(k)‖` in any norm
`N` and the norm it induces.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 3.12. -/
@[blueprint "ctds:lemma:discrete-time-bounds:i"
  (title := "One-step bound for a discrete-time linear system")
  (statement := /-- Given a norm $N$ on $\mathbb{K}^n$ (\cref{def:vectorNorm}) and a trajectory
    $x$ of the discrete-time LTI system $x(k+1) = A x(k) + B u(k)$ (\cref{def:discreteLTI},
    \cref{def:discreteLTV-forcedBy}), for all $k \in \mathbb{N}$,
    \[ N(x(k+1)) \le \|A\|\, N(x(k)) + N(B u(k)), \]
    where $\|A\|$ is the norm induced by $N$ (\cref{def:vectorNorm-opNorm}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~3.12. -/)
  (proof := /-- $N(x(k+1)) = N(A x(k) + B u(k)) \le N(A x(k)) + N(B u(k))$ by the triangle
    inequality, and $N(A x(k)) \le \|A\| N(x(k))$ by the definition of the induced norm. -/)]
theorem norm_trajectory_succ_le (sys : DiscreteLTI X U Y 𝕜) (N : VectorNorm 𝕜 (X → 𝕜))
    {u : ℕ → U → 𝕜} {x : ℕ → X → 𝕜}
    (hx : (sys.forcedBy u).IsTrajectory x)
    (k : ℕ) :
    N (x (k + 1)) ≤ N.opNorm sys.A * N (x k) + N (sys.B *ᵥ u k) := by
  rw [hx k, DiscreteLTV.vectorField_apply, toLTV_A, toLTV_B]
  calc N (sys.A *ᵥ x k + sys.B *ᵥ u k) ≤ N (sys.A *ᵥ x k) + N (sys.B *ᵥ u k) :=
        map_add_le_add N _ _
    _ ≤ N.opNorm sys.A * N (x k) + N (sys.B *ᵥ u k) := by
        gcongr
        exact N.le_opNorm sys.A (x k)

/-- **The trajectory bound for a discrete-time linear system**:
`‖x(k)‖ ≤ ‖A‖ᵏ ‖x(0)‖ + ∑_{s < k} ‖A‖^(k - s - 1) ‖B u(s)‖`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 3.12. -/
@[blueprint "ctds:lemma:discrete-time-bounds:ii"
  (title := "Trajectory bound for a discrete-time linear system")
  (statement := /-- Given a norm $N$ on $\mathbb{K}^n$ (\cref{def:vectorNorm}) and a trajectory
    $x$ of the discrete-time LTI system $x(k+1) = A x(k) + B u(k)$ (\cref{def:discreteLTI},
    \cref{def:discreteLTV-forcedBy}), for all $k \in \mathbb{N}$,
    \[ N(x(k)) \le \|A\|^k N(x(0)) + \sum_{s=0}^{k-1} \|A\|^{k-s-1} N(B u(s)), \]
    where $\|A\|$ is the norm induced by $N$ (\cref{def:vectorNorm-opNorm}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~3.12. -/)
  (proof := /-- Induction on $k$ from \cref{ctds:lemma:discrete-time-bounds:i}: the bound is an
    equality at $k = 0$, and if it holds at $k$, the one-step bound gives
    $N(x(k+1)) \le \|A\| \bigl(\|A\|^k N(x(0)) + \sum_{s=0}^{k-1} \|A\|^{k-s-1} N(B u(s))\bigr)
    + N(B u(k)) = \|A\|^{k+1} N(x(0)) + \sum_{s=0}^{k} \|A\|^{k-s} N(B u(s))$. -/)]
theorem norm_trajectory_le (sys : DiscreteLTI X U Y 𝕜) (N : VectorNorm 𝕜 (X → 𝕜))
    {u : ℕ → U → 𝕜} {x : ℕ → X → 𝕜}
    (hx : (sys.forcedBy u).IsTrajectory x)
    (k : ℕ) :
    N (x k) ≤ N.opNorm sys.A ^ k * N (x 0) +
      ∑ s ∈ Finset.range k, N.opNorm sys.A ^ (k - s - 1) * N (sys.B *ᵥ u s) := by
  -- the induction is Mathlib's discrete Grönwall at the constant rate `‖A‖`
  have htrajectory := discrete_gronwall_prod_general (u := fun k => N (x k))
    (b := fun s => N (sys.B *ᵥ u s)) (c := fun _ => N.opNorm sys.A) (n₀ := 0)
    (fun n _ => sys.norm_trajectory_succ_le N hx n) (fun _ _ => norm_nonneg _) (Nat.zero_le k)
  simp only [Finset.prod_const, Nat.card_Ico, ← Finset.range_eq_Ico, Finset.card_range]
    at htrajectory
  simpa only [mul_comm (N _), Nat.sub_add_eq] using htrajectory

/-- **The uniform bound for a discrete-time linear system with `‖A‖ < 1`**: if `‖B u(k)‖ ≤ β` for
all `k`, then `‖x(k)‖ ≤ ‖A‖ᵏ ‖x(0)‖ + β / (1 - ‖A‖)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 3.12. -/
@[blueprint "ctds:lemma:discrete-time-bounds:iv:sup"
  (title := "Uniform bound for a contracting discrete-time linear system")
  (statement := /-- Given a norm $N$ on $\mathbb{K}^n$ (\cref{def:vectorNorm}) with induced norm
    $\|A\| < 1$ (\cref{def:vectorNorm-opNorm}), a trajectory $x$ of the discrete-time LTI system
    $x(k+1) = A x(k) + B u(k)$ (\cref{def:discreteLTI}, \cref{def:discreteLTV-forcedBy}),
    and $\beta$ with $N(B u(k)) \le \beta$ for all $k$, for all $k \in \mathbb{N}$,
    \[ N(x(k)) \le \|A\|^k N(x(0)) + \frac{\beta}{1 - \|A\|}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~3.12. -/)
  (proof := /-- \cref{ctds:rem:discrete-time-bounds-sequences:sup} with $p(k) = N(x(k))$,
    $q(k) = N(B u(k))$ and $\theta = \|A\|$, whose recursion is
    \cref{ctds:lemma:discrete-time-bounds:i}. -/)]
theorem norm_trajectory_le_of_norm_input_le (sys : DiscreteLTI X U Y 𝕜)
    (N : VectorNorm 𝕜 (X → 𝕜))
    (hA : N.opNorm sys.A < 1)
    {u : ℕ → U → 𝕜} {x : ℕ → X → 𝕜} {β : ℝ}
    (hβ : ∀ k, N (sys.B *ᵥ u k) ≤ β)
    (hx : (sys.forcedBy u).IsTrajectory x)
    (k : ℕ) :
    N (x k) ≤ N.opNorm sys.A ^ k * N (x 0) + β / (1 - N.opNorm sys.A) :=
  discrete_gronwall_sup (p := fun k => N (x k)) (θ := N.opNorm sys.A)
    (fun _ => apply_nonneg N _) hβ ⟨norm_nonneg _, hA⟩ (sys.norm_trajectory_succ_le N hx) k

/-- **The asymptotic bound for a discrete-time linear system with `‖A‖ < 1`**:
`limsup ‖x(k)‖ ≤ limsup ‖B u(k)‖ / (1 - ‖A‖)` for a bounded input term.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 3.12. -/
@[blueprint "ctds:lemma:discrete-time-bounds:iv:limsup"
  (title := "Asymptotic bound for a contracting discrete-time linear system")
  (statement := /-- Given a norm $N$ on $\mathbb{K}^n$ (\cref{def:vectorNorm}) with induced norm
    $\|A\| < 1$ (\cref{def:vectorNorm-opNorm}), and a trajectory $x$ of the discrete-time LTI
    system $x(k+1) = A x(k) + B u(k)$ (\cref{def:discreteLTI},
    \cref{def:discreteLTV-forcedBy}) with $k \mapsto N(B u(k))$ bounded above,
    \[ \limsup_{k \to +\infty} N(x(k)) \le \frac{1}{1 - \|A\|}
      \limsup_{k \to +\infty} N(B u(k)). \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~3.12. -/)
  (proof := /-- \cref{ctds:rem:discrete-time-bounds-sequences:limsup} with $p(k) = N(x(k))$,
    $q(k) = N(B u(k))$ and $\theta = \|A\|$, whose recursion is
    \cref{ctds:lemma:discrete-time-bounds:i}. -/)]
theorem limsup_norm_trajectory_le (sys : DiscreteLTI X U Y 𝕜) (N : VectorNorm 𝕜 (X → 𝕜))
    (hA : N.opNorm sys.A < 1)
    {u : ℕ → U → 𝕜} {x : ℕ → X → 𝕜}
    (hBu_bdd : IsBoundedUnder (· ≤ ·) atTop fun k => N (sys.B *ᵥ u k))
    (hx : (sys.forcedBy u).IsTrajectory x) :
    limsup (fun k => N (x k)) atTop ≤
      limsup (fun k => N (sys.B *ᵥ u k)) atTop / (1 - N.opNorm sys.A) :=
  discrete_gronwall_limsup (fun _ => apply_nonneg N _) (fun _ => apply_nonneg N _) hBu_bdd
    ⟨norm_nonneg _, hA⟩ (sys.norm_trajectory_succ_le N hx)

end DiscreteLTI

end LinearSystems
