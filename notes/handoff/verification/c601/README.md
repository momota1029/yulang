# C601 focused verification

Fixed starting work tree: 482300fd176634d75e8e408ff0e995fd1d519541.
Integration: c86329001bf87fb3d9283efadb07f925c7b97124.
Official Lean 4.35.0, executable SHA256 bf8d54e4714cc4b03d3f6bb34c83b7202b87e49c8bfcbff6895c085bb90ceb38.
All focused runs use -j 1 --trust=0 -DwarningAsError=true. For the combined
stage the fixed predecessor dependency closure is 4,440 Lean sources;
4,371 source-/dependency-matched existing cache outputs and 69 rebuilt.
Whole Lake, whole verify-lean and the aggregate are not asserted.
The three short audit modules are lean/Audit/Cycle601S4A/B/C.lean.

Source theorem: unchanged_scoped_S4_correlated_scheme_holds.
Literal solver: actual_original_solver_is_sound_and_jointly_principal.
Both distinguish raw soundness, joint retraction and least positive item.
Only the canonical A2 grammar is in scope; no signed-row solve, post-write
equality, dictionary, selection, K2 or release is claimed.

## Independent archive and test-only code

Use the 41 original fixtures, 3 Rust-readable outside-domain controls and
parser-rows.txt at the prior C599 work pin
7b6e584e5c4c1d58ee7aee349864313864912543. The blob pins are recorded
separately. C601 does not rebuild Rust.

Command: python3 generate601.py ARCHIVE/fixtures ARCHIVE/parser-rows.txt
lean/Yulang/GeneralDeclarativeI65I74SurfaceA2S4Corpus601.lean corpus-oracle.json
(all on one line). Compare the generated source to Corpus601.lean.txt,
compile it as an auxiliary module, and run Replay601.lean.txt with strict
Lean. Compare physical q/i, written recursive binder origins, chosen noun
or aliased item, one-way/alias order, addresses, empty pre-steps and impl
source ordinals against independent data. Validate S1-S4 prepared results.
Two parameter choices are tested: all bottom and a distinct nominal atom
per physical slot. Finite observations zero through three give an executable
cross-check; they do not replace the theorem at every depth.
KernelShapeProbe601.lean.txt displays the two solver templates and their
parameter holes. Neither probe is imported by production Yulang.

## Stage D: exact image and independently authored stress

Cycle601S4D audits five additional declarations (70 total). The executed
solver has exactly the simultaneous model image up to JointSame, including
arbitrary invariant observations of the entire assignment. Physical syntax
inspection is not assumed invariant; this is not a shortcut to S5 or K2.
A separate exact equality proves every parameter row is copied, not defaulted.

The auxiliary Stress601.lean.txt generates 16 original canonical byte
sources with 0–21 recursive blocks, both shared and distinct field labels.
It checks all 122 written calls, including physical source/edge rosters,
S1–S4 preparation, least item, receiver correlation, and 1,532 return/field
pair observations for each of two kinds of parameter: a distinct atom and a
nested nominal+record argument. These are not part of the Rust parser corpus.
Run replay-published-d.sh.txt after the stage-C published replay.
