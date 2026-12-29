# Grouped sole list-rest binders

The same unambiguous binder is written directly or under transparent
parentheses. In a sole rest list pattern it denotes the original list.
The existing nominal-name and list-center checks remain authoritative.

Run with release CLIs from the repository root:

    python3 notes/verification/grouped-sole-rest/check.py "$candidate" "$base" --json report.json

This compares direct and grouped source in entry and linked files, both
check and run. The direct controls remain raw-identical to the baseline.
Grouped non-list, wrong-element and refutable patterns must still reject.
Native tests cover ordinary and CPS execution of the same fixture.

After building the actual Playground Wasm package:

    node notes/verification/grouped-sole-rest/check-playground.mjs "$PWD"

Compare fresh and incremental execution of an edit adding parentheses,
including UTF-8 offsets and returning to the direct spelling. No arbitrary
spread subpattern, alias, alternative, or new semantics are introduced.
