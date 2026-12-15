---
name: Formalization proposal
about: Propose definitions and theorems before proving them
title: "Formalize: "
labels: enhancement
---

## Source

<!-- Author, title, edition or year, and the items you want to formalize. -->

## Statements

<!-- Definitions and main theorems, with proofs left as `sorry`. The code must compile.
     Give the source item above each statement. Replace the example below. -->

```lean
import ControlLib.Stability.Continuous.LyapunovFunctions

namespace ContinuousSystem

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Reference: Khalil, *Nonlinear Systems* (3rd ed.), the uniform stability theorem. -/
theorem uniformlyStable_example {s : ContinuousSystem E Unit Y} {V : ℝ → E → ℝ} {x_eq : E}
    {D : Set E} (hV : s.IsUniformLyapunovFunction V x_eq D) : s.UniformlyStable x_eq := by
  sorry

end ContinuousSystem
```

## New definitions

<!-- For each one: the closest existing definition in ControlLib or Mathlib, and why it does not
     fit. "None" if none. -->

## Differences from the source

<!-- Where a statement differs from the source, and why. "None" if none. -->

## Planned PRs

<!-- Preliminaries first, one PR per topic, then the main results. -->
