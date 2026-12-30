/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import ControlLib.Contraction.Systems.Defs
public import ControlLib.Norms.LipschitzAlmostEverywhere
public import Architect

/-!
# Contractivity of systems with locally Lipschitz vector fields

A locally Lipschitz vector field is differentiable almost everywhere, and the grades of
contractivity of its system are conditions on the Jacobian at almost every point:

* `ContinuousSystem.isInfinitesimallyContractingOn_iff_ae_logNorm_le` — infinitesimal
  contractivity with rate `c` is `μ(DF) ≤ -c` almost everywhere;
* `DiscreteSystem.isContractingOn_iff_ae_norm_le` — contractivity with factor `ρ` is
  `‖DF‖ ≤ ρ` almost everywhere.

Both follow from the formulas for the Lipschitz and one-sided Lipschitz constants as essential
suprema, in `ControlLib/Norms/LipschitzAlmostEverywhere.lean`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped LogNorm Lipschitz ENNReal NNReal

/-! ### The grades of contractivity for locally Lipschitz maps -/

section Grades

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]
  {U Y : Type*} {C : Set E}

/-- **Infinitesimal contractivity of a locally Lipschitz vector field**: on a convex set `C` with
nonempty interior, if for almost every `t` the vector field is locally Lipschitz on `C`, the
system is infinitesimally contracting with rate `c` on `C` exactly when, for almost every `t`,
`μ(DF t x) ≤ -c` for almost every `x` in the interior of `C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 4.16. -/
@[blueprint "ctds:rem:contractivity-locally-Lipschitz:continuous"
  (title := "Infinitesimal contractivity of a locally Lipschitz vector field")
  (statement := /-- Let $E$ be a nontrivial finite-dimensional real normed space with a Haar
    measure (on $\mathbb{R}^n$, Lebesgue measure) and $C \subseteq E$ convex with nonempty
    interior.  Suppose that, for almost every $t$, $x \mapsto F(t, x, u(t))$ is locally Lipschitz
    on $C$.  The system is infinitesimally contracting with rate $c$ on $C$
    (\cref{def:continuousSystem-isInfinitesimallyContractingOn}) if and only if, for almost
    every $t$,
    \[ \mu\bigl(DF(t, x)\bigr) \le -c \quad \text{for almost every } x \in \operatorname{int} C \]
    (\cref{def:logNorm}), where $DF(t, x)$ is the derivative of $x \mapsto F(t, x, u(t))$.  At
    $c = 0$ this characterizes infinitesimal nonexpansiveness, at $c > 0$ strong infinitesimal
    contractivity.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Remark~4.16. -/)
  (proof := /-- At every $t$ where the vector field is locally Lipschitz on $C$,
    \cref{ctds:eq:osL-ae-Jacobian-appendix} for the regular pairing of the norm gives
    $\operatorname{osL}(F(t, \cdot, u(t))) = \operatorname{ess\,sup}_{x \in \operatorname{int} C}
    \mu(DF(t, x))$ on $C$, which is at most $-c$ if and only if $\mu(DF(t, x)) \le -c$ for almost
    every $x$ in the interior.  Both sides hold at almost every $t$ together, intersecting with
    the full-measure set of the hypothesis. -/)]
theorem ContinuousSystem.isInfinitesimallyContractingOn_iff_ae_logNorm_le [Nontrivial E]
    {s : ContinuousSystem E U Y} {u : ℝ → U} {c : ℝ}
    (hCc : Convex ℝ C)
    (hCi : (interior C).Nonempty)
    (hF : ∀ᵐ t, LocallyLipschitzOn C (s.vectorField u t)) :
    s.IsInfinitesimallyContractingOn u C c ↔
      ∀ᵐ t, ∀ᵐ x ∂(ν.restrict (interior C)), μ (fderiv ℝ (s.vectorField u t) x) ≤ -c := by
  -- at every `t` where the vector field is locally Lipschitz, `osL = ess sup μ (DF)` on `C`
  refine Filter.eventually_congr (hF.mono fun t ht => ?_)
  rw [← RegularPairing.ofNorm_oneSidedLipschitz,
    (RegularPairing.ofNorm E).oneSidedLipschitz_eq_essSup_logNorm (ν := ν) hCc hCi ht,
    essSup_le_iff_ae_le]
  simp only [EReal.coe_le_coe_iff]

/-- **Contractivity of locally Lipschitz maps in discrete time**: on a convex set `C` with
nonempty interior, if every next-state map is locally Lipschitz on `C`, the system is contracting
with factor `ρ` on `C` exactly when, for every `k`, `‖DF k x‖ ≤ ρ` for almost every `x` in the
interior of `C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 4.16. -/
@[blueprint "ctds:rem:contractivity-locally-Lipschitz:discrete"
  (title := "Contractivity of locally Lipschitz maps in discrete time")
  (statement := /-- Let $E$ be a finite-dimensional real normed space with a Haar measure (on
    $\mathbb{R}^n$, Lebesgue measure) and $C \subseteq E$ convex with nonempty interior.  Suppose
    every next-state map $x \mapsto F(k, x, u(k))$ is locally Lipschitz on $C$.  The
    discrete-time system is contracting with factor $\rho$ on $C$
    (\cref{ctds:def:discrete-contractivity}) if and only if, for every $k \in \mathbb{N}$,
    \[ \bigl\|DF(k, x)\bigr\| \le \rho \quad \text{for almost every }
      x \in \operatorname{int} C, \]
    where $DF(k, x)$ is the derivative of $x \mapsto F(k, x, u(k))$.  At $\rho = 1$ this
    characterizes nonexpansiveness, at $\rho < 1$ strong contractivity.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Remark~4.16. -/)
  (proof := /-- At each $k$, \cref{ctds:eq:Lip-ae-Jacobian} gives
    $\operatorname{Lip}(F(k, \cdot, u(k))) = \operatorname{ess\,sup}_{x \in \operatorname{int} C}
    \|DF(k, x)\|$ on $C$, which is at most $\rho$ if and only if $\|DF(k, x)\| \le \rho$ for
    almost every $x$ in the interior. -/)]
theorem DiscreteSystem.isContractingOn_iff_ae_norm_le
    {s : DiscreteSystem E U Y} {u : ℕ → U} {ρ : ℝ≥0}
    (hCc : Convex ℝ C)
    (hCi : (interior C).Nonempty)
    (hF : ∀ k, LocallyLipschitzOn C (s.vectorField u k)) :
    s.IsContractingOn u C ρ ↔
      ∀ k, ∀ᵐ x ∂(ν.restrict (interior C)), ‖fderiv ℝ (s.vectorField u k) x‖ ≤ ρ := by
  -- at each `k`, `Lip = ess sup ‖DF‖` on `C`
  refine forall_congr' fun k => ?_
  rw [lipschitzConstant_eq_essSup_norm (ν := ν) hCc hCi (hF k), essSup_le_iff_ae_le]
  simp only [ENNReal.ofReal_le_coe]

end Grades
