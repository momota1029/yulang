# I-124 stage 2, frozen reader gap (C631)

The fixed frame is `5679f7dce01df5f01c98429d6c2c7419d2c02aa0`.
The two-position solver correctness and the byte-reader question are different.

## Verified independent results

The two actual ordinary positions use separate endpoints and exact spans in
any successful run. Every stored visit refers to one of those spans and
endpoints. The position-model equivalence is proved using the actual §10.23
solver theorem. Written calls (the four term variants) round-trip; matching
the two head positions, individual head K2 and cyclic capture have separate
lexical/run theorems. The focused strict audit has 24 entries, all standard
core axioms only. No claim of a whole-package build.

## Reproduced obstruction

The frozen raw pattern syntax recursively permits
`({n: ({m: 'a})})`. Its lexical Boolean succeeds; the frozen pattern
reader rejects it. The outer record split expects two pieces, but the inner
field contributes a second separator. The original supplied fixture
`multi-fixtures/nested-record-reader-gap.yu` changes only the first
pattern of the non-winning `azure` alternative in
`multi-fixtures/second-distinguishes.yu`; the original flat control
decodes and the nested file does not. There are six strict runtime checks.
No claim that the complete frozen proposition has already been refuted **in
Lean**: the counterexample's complete independent raw premises and lexical
file failure still need a combined kernel proof.

An isolated first-field-separator trial, in a different module, reads the
concrete nested pattern, preserves an existing list/record pattern, and
rejects one malformed field (these three trial facts are Lean-checked).
The trial is not wired into the frozen reader and does not assert a revised
whole-grammar round-trip or change the language decision, K2 or integration.
