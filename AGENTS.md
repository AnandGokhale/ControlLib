# Instructions for coding agents

ControlLib is a Lean 4 + Mathlib library for control theory. `CONTRIBUTING.md` describes
the workflow: statements are approved in an issue before they are proved, and PRs are small.

If you are formalizing a paper in a project that imports ControlLib, follow
https://anandgokhale.github.io/ControlLib/formalize/ instead. Of this file, only "Writing statements"
applies to you.

## Before writing a declaration

- Search this library and Mathlib first. For this library, `node scripts/search.js comparison lemma`
  finds results by what they say: it searches titles, statements in English and Lean names, and
  prints each result's name, file and statement. Then `grep -rn` over `ControlLib/`; for Mathlib,
  `exact?`, Loogle and LeanSearch. Use what exists; never restate a Mathlib lemma under a new name.
- One definition per topic. If the existing one does not fit, stop and propose a change to it;
  never add a second version.
- Put the result in the existing file for its concept. Definitions go in `Defs*.lean` files;
  general mathematics goes in `ControlLib/Analysis/`, `ControlLib/MatrixAlgebra/` or
  `ControlLib/Norms/`.
- Every file is a Lean module: `module`, imports (`public import` if statements need it),
  module docstring, `@[expose] public section`. `@[blueprint]` needs `public import Architect`.
- A public definition cannot use a `private` declaration; make the helper public.

## Writing statements

- State results on objects: a property of solutions is about a `ContinuousSystem` and its
  `stateTransitionMap`, never a raw `f` with a curve `φ`.
- Name a time-invariant system by its constructor: `autonomousTI f` for `ẋ = f(x)`,
  `controlledTI f` for `ẋ = f(x, u)`. Never take an arbitrary system with a hypothesis tying its
  field to a function (`hF : ∀ t x, s.F t x () = f x`).
- A general time-varying system with no controls is a variable, `s : ContinuousSystem E Unit`, and
  its field is `s.vectorField t x`, never `s.F t x ()`. Use `autonomousTV` only when the system is a
  specific formula, as in `autonomousTV fun t x => s.vectorField t x + G t x`.
- Trajectory-level properties take no input signal. Apply the signal first:
  `(s.forcedBy u).IsTrajectoryOn x I`.
- A system has no output. Only a statement that uses the readout takes a
  `ContinuousSystemWithOutput`.
- Work in a normed space `E`; add finite dimension or an inner product only where needed. Assume
  regularity only on the region the result is about; the global case is `univ`.
- Use names a control theorist would recognize. No new notation.
- State the most general result the proof gives. Delete every unused hypothesis; never
  silence the unused-variable linter with `_`.
- One fact per declaration: split a statement with three or more `∧`-parts.
- No `@` in statements, no `\texttt` in blueprint prose.
- Write numeric binders with their type: `∃ c > (0 : ℝ), …`. If `c` only appears as a
  scalar in `c • x`, Lean otherwise elaborates `c` as `ℕ`.
- Never change the statement of an existing public declaration without saying so in the
  PR description, with its callers updated in the same change.

## Documentation

- Every public declaration gets a docstring and a `@[blueprint "label" …]` node, plus an
  `\inputleannode{label}` line in `blueprint/src/content.tex`.
- Two kinds of declaration need no node: `private` steps of one proof, and lemmas that only
  restate a field of a structure.
- If you change a statement, reread its blueprint text; nothing checks that the two agree.
- Labels start with the kind: `thm:` / `lem:` / `def:` / `cor:`. Reuse a prefix already in
  `content.tex`; don't invent one.
- Results from a textbook end their docstring and blueprint statement with
  `Reference: <Author>, *<Title>* (<edition>), <item>.` Prose describes the mathematics and
  never mentions the source; supporting lemmas carry no textbook reference.

## Editing

- Edit Lean files site by site. Never run `sed`, regex replacements or other bulk
  rewrites over Lean source.
- When several agents work in parallel, give each its own file; two agents never edit or
  build the same file at once.
- No `sorry`, no `admit`, no custom axioms.

## Before opening a PR

```bash
lake build --wfail                                # any warning fails CI
lake lint                                         # docstrings, unused arguments
lake exe mk_all                                   # ControlLib.lean lists every file
python3 scripts/check_rules.py --base origin/main # conventions, on the lines you added
python3 scripts/check_blueprint_labels.py         # no dangling or duplicate labels
```

Then fill in `.github/pull_request_template.md`.
