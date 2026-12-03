# C600 focused reproductions (not a whole-tree build)

Integration: `c86329001bf87fb3d9283efadb07f925c7b97124`. Starting work version:
`7b6e584e5c4c1d58ee7aee349864313864912543`. Official Lean 4.35.0,
binary SHA-256 `bf8d54e4714cc4b03d3f6bb34c83b7202b87e49c8bfcbff6895c085bb90ceb38`.
The focused pre-run closure has 4,425 source blobs under the fixed work tree.
Reuse a known strict cache only for matching source bytes and matching
transitive dependencies. The pre-run replay rebuilt the 54 remaining modules.
No Lake aggregate build, aggregate audit, or verify-lean was run on the whole repository.

## Required strict source check

Compile the new modules in order with a separate olean output tree:
Goal, Names, Grammar, Row, Positions, Examples, Catalogue, Checks,
CheckedDecl, Compose, Exact, S2Link, Handoff, Controls, CompleteCatalogue.
The prefix is `Yulang.GeneralDeclarativeI65I74SurfaceA2S3` and the suffix
is `600`. Run the three small `lean/Audit/Cycle600S3*.lean` files.
Use `lean -j 1 --trust=0 -DwarningAsError=true` throughout.

The structural output is the nonvacuous fixed
`ScopedS3OriginalDeclarationLowering600`. The full byte-domain iff is
`original_S3_checker_iff_entire_written_table`. Narrow coverage is a
canonical A2 file, not arbitrary production Yulang syntax or compiler behavior.
No new selection, raw constraint equality, K2, release, or output writing is claimed.

## Independently generated real-CST comparisons

Use archived C599 `fixtures/`, `negative-fixtures/` and `parser-rows.txt`
from the starting work version. The latter is frozen output of the prior
production `yu-syntax::parse_file` probe; see C599's Rust binary/source
receipts. C600 did **not** rerun Rust and does not claim a Rust semantic check.

```sh
python3 generate600.py ../c599/fixtures ../c599/parser-rows.txt \
  lean/Yulang/GeneralDeclarativeI65I74SurfaceA2S3Corpus600.lean oracle-summary.json
python3 cross600.py lean/Yulang/GeneralDeclarativeI65I74SurfaceA2S3Corpus600.lean \
  ../c599/negative-fixtures lean/Yulang/GeneralDeclarativeI65I74SurfaceA2S3CrossData600.lean cross-oracle.json
```

Compare both generated test modules to the archived `.lean.txt` equivalents,
compile them (they are not production imports), and run Replay600 and CrossReplay600.
They compare complete typed row stamps, heads, clauses, field terms, and local
producer IDs. The mutation suite only concerns table claims; the cross-file
test demonstrates an exact table is not a hash of the original file. The
three Rust-readable controls are outside the canonical domain; they are
not claims of syntax rejection by Rust.

## Next-stage experiment (separate from the S3 theorem)

S4Probe600 uses the existing, pinned `RegularSchemeInference`. The finite
structural graph is three nodes for return, record RHS and item, not the
nominal receiver and not a new source-domain theorem. It records real S2
edge numbers from the Keep and inspect controls, the solver cache, all-model
principal-instance exactness, a sound least item for the three-node graph,
and an arbitrary top-parameter contrast. S4NominalBoundary600 ties the two real original calls to the raw nominal
problem, checks two fitting models, proves the least return/item and refutes
a least fitting receiver. S4Transport600 compiles the two auxiliary probes
as local oleans and packs the actual finite solver result into the nominal
block; the exact original runs, all-depth fit and least item are checked.
Use the same strict flags for these three auxiliary files; none is imported
by production Yulang. This does not give a generic nominal transport, full
source-domain S4, or the K2 inspection rule.
