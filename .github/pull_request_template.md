## Summary

<!-- Link the issue where the statements were approved, if there is one. -->

<!-- What this PR adds or changes, in a few sentences. Source: author, title, edition. -->

## New public declarations

<!-- One line each: Lean name, blueprint label, one-phrase statement. -->

## Changed or generalized statements

<!-- Existing declarations whose statement changed (dropped hypotheses, weaker assumptions,
     renames), and the callers updated. "None" if none. -->

## Deviations from the source

<!-- Where the Lean statement differs from the cited result, and why. "None" if none. -->

## Checks

- [ ] `lake build --wfail`
- [ ] `lake lint`
- [ ] `lake exe mk_all`
- [ ] `python3 scripts/check_rules.py --base origin/main`
- [ ] `python3 scripts/check_blueprint_labels.py`
- [ ] No custom axioms
- [ ] I have read every statement in this PR; each matches its source or is listed under
      "Deviations", and I can explain it in review
