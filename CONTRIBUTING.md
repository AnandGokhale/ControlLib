# Contributing to ControlLib

See `README.md` to build the project. If you use a coding agent, give it `AGENTS.md`.

## What fits in ControlLib

A contribution should be:

1. **Small and digestible.** A reviewer can read and understand all of it in one sitting.
2. **From a standard source**, such as a textbook or a well-known paper.
3. **A basic result** in some field of control theory. Any field is welcome.

Anything else, such as the new results of your own paper, belongs in a project that imports
ControlLib. See [Formalize your paper](https://anandgokhale.github.io/ControlLib/formalize/).

For a larger project, such as formalizing a whole textbook, please contact
[Anand Gokhale](mailto:anand_gokhale@ucsb.edu).

## Workflow

1. **Open an issue with the statements.** Use the *Formalization proposal* template: definitions
   and main theorems in Lean that compiles, proofs left as `sorry`, and a source for each. Wait
   for approval before proving them. Small fixes and single lemmas can skip this step.
2. **Prove them in small PRs**, one topic per PR.

**By submitting a PR, you confirm that you have read every statement in it, that each one matches
its source or the PR says how it differs, and that you can explain it in review.** This holds
whether you or an AI tool wrote it.

## Statements

- **One definition per topic.** Use ours whenever possible, and search ControlLib and Mathlib
  before adding one. If ours does not fit, propose a change to it in the issue, not a second
  version.
- **State results on objects.** A property of solutions is about a `ContinuousSystem` `s`, as in
  `s.UniformlyStable x_eq`, not about a function `f` and a curve `φ`.
- **Name a time-invariant system by its constructor.** `autonomousTI f` is `ẋ = f(x)` and
  `controlledTI f` is `ẋ = f(x, u)`, as in
  `(autonomousTI f).GloballyAsymptoticallyStable x_eq`. Do not take an arbitrary system with a
  hypothesis tying its field to `f`. A general time-varying system with no controls is a variable
  `s`, with field `s.vectorField t x`; use `autonomousTV` only for a specific formula.
- **Apply an input signal once**, with `s.forcedBy u`, as in `(s.forcedBy u).IsTrajectoryOn x I`.
  A system has no output; a statement that uses the readout takes a `ContinuousSystemWithOutput`.
- **Be general.** Delete unused hypotheses, work in a normed space `E` where possible, and assume
  regularity only on the region the result is about.
- **One fact per declaration.** Split a statement with three or more `∧`-parts.
- **Use names a control theorist would recognize.** Do not add notation.

| Topic | Definitions | Location in `ControlLib/` |
|---|---|---|
| Systems and trajectories | `ContinuousSystem`, `DiscreteSystem`, `ContinuousSystemWithOutput`, `DiscreteSystemWithOutput` | `Systems/` |
| Stability | `Stable`, `UniformlyStable`, … | `Stability/Continuous/Defs.lean` |
| Comparison functions | `ClassK`, `ClassKInfty`, `ClassKL` | `Comparison/` |
| Norms | `VectorNorm`, `RegularPairing` | `Norms/Defs.lean` |

## Files and documentation

- Add to the existing file for the topic, and copy its header: every file is a Lean module.
- No `sorry`, `admit` or custom axioms.
- Write proofs to be read; length does not matter.
- Every public declaration needs a docstring, a `@[blueprint]` node, and an `\inputleannode` line
  in `blueprint/src/content.tex`. `Stability/Continuous/LyapunovTheorems.lean` has examples.
- Every control-theory result ends its docstring and blueprint statement with its source:
  `Reference: Khalil, *Nonlinear Systems* (3rd ed.), Theorem 4.10.`
- If you change a statement, reread its blueprint text. Nothing checks that the two agree.

## Before you open a PR

Commit your changes, then run the checks CI runs:

```bash
lake exe mk_all                                   # ControlLib.lean lists every file
lake build --wfail                                # any warning fails
lake lint                                         # docstrings, unused arguments
python3 scripts/check_rules.py --base origin/main # conventions, on the lines you added
python3 scripts/check_blueprint_labels.py         # blueprint references
```
