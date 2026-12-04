# Lean refutation of the frozen stage-2 forward implication

`frozen_stage_two_has_nested_record_counterexample` proves
`¬ ScopedTwoOrdinaryStructuralInputsI124` against the original, unchanged
fixed stage-2 frame and checker. This is a kernel proof of the complete
counterexample, not a conclusion drawn only from the runtime fixture.

Its independently authored source fulfils `CanonicalMulti` and
`RawMulti`. Exact blocks, LF framing, ordinary call lines, declaration
partition, and the unique two-argument role name are read in the
frozen reader's own order. The competing declaration's nested record
causes its row parser to return none, hence the whole file decoder
fails. Consequently no pair of report/wire can pass the forward
requirement for these original bytes. The proof builds the exact
byte spelling by the authored emitter; a separate regression reads
back its equality to the on-disk UTF-8 fixture. Five strict focused
axiom checks include the proposition-level refutation.

This refutes the forward claim. It does not refute the separate actual
position solver theorem, nor assert that the reverse direction is
false. The frozen implementation and goal were not edited. The
isolated trial in `decoder-trial.md` supplies a proven recursive
pattern-level repair and a positive full-file regression; it is not
a replacement proof of the corrected universal statement.
