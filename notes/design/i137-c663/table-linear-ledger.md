# Header capability provenance and single-pass explanations

The pinned Rust full parse [merges imported entries
first](https://github.com/momota1029/yulang/blob/5000431825d0f1bb0aac32d4f765054f8a57eaa2/crates/yu-syntax/src/operator_compilation.rs#L49-L77),
expanded by present fixity, then incoming local header facts. An
identical spelling and fixity retains the first capability; a different
fixity on the same spelling can still be installed. The builder has no
default dynamic facts. This is separate from built-in token syntax.

The Lean model proves a successful build lookup is exactly the first
matching (word, fixity) key in that original sequence. The first
byte-zero canonical mod line still prevents collecting later local
header facts in the translated first-token branch; choosing the empty
imported environment then gives an empty effective dynamic table.
An external imported table can still contribute regardless of that local
seal. This is a finite capability model, not a general Rust matching
trie, Unicode tokenizer, or a claim that the actual application's
imported context was empty. The slice is verified against 4 more exact
Git blobs in addition to the first phase's 17.

The [earlier explanation](guarded-diagnostic-ledger.md) had exact original
UTF-8 markers but recomputed remaining scalar lengths per step. A second
Lean implementation uses an event-width certificate (1 or 2 scalars)
and a reversed prefix, no repeated suffix-length scans. It is proved for
all inputs, fuel and initial state to give exactly the earlier outcome
and source marker. Four real prefix fixtures and four generated tapes
confirm that equality. Observed offsets 1086 bytes/1049 scalars for
both edited escape cases retain different explanatory reasons. A single
local timing comparison is illustrative only, not an engine benchmark
or real Rust execution.
