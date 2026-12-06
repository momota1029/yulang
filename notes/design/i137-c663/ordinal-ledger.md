# The second ordinal is not a token index

Pinned [structural_diagnostic.rs, root traversal](https://github.com/momota1029/yulang/blob/5000431825d0f1bb0aac32d4f765054f8a57eaa2/crates/yu-syntax/src/structural_diagnostic.rs#L231-L355)
walks children_with_tokens. It advances the direct-root ordinal only on
Node, before dispatching the child by kind. Preserve the index at that
point, then filter binding statements. Do not enumerate the filtered
bindings or count leading raw tokens as nodes. Some diagnostics emitted
on the special top-level Missing/Error/Invalid paths use the current
outer ordinal (None), not the incremented child ordinal. Hence neither
filtering by an owner tag alone nor treating every missing owner as a
projection error is faithful to this observation.

RootOrdinal663 models this counting separately from the production
traversal and C662's source byte check. It proves, for every mixed finite
sequence (away from Rust's explicit u32 overflow failure), that dropping
the element index gives exactly sequential numbering of the child nodes.
A root ordinal identifies at most one element. Prepending root trivia
tokens may shift element indices but does not move direct-root ordinals.
These facts are independent of the user's original lexical block
ordinal, which is never reconstructed by mixing these counts.

The second group checks the concrete safety policy: an unknown-owner
zero-width Missing on the terminal window endpoint prevents acceptance.
A positive range that starts just beyond that endpoint does not touch.
This is a comparison alongside the same-owner test, not a claim that
the real Rust parser emitted this concrete test recovery.

## Side check: field-name versus NUD word

[Lexical stage](https://github.com/momota1029/yulang/blob/5000431825d0f1bb0aac32d4f765054f8a57eaa2/crates/yu-syntax/src/lexical/lexer.rs#L107-L205)
gives the already acquired word NUD keyword priority over a dynamic
match only for `if`, `case`, `catch`. The LED field path has no such
keyword reservation; if dynamic matching finds no operator, the
fallback consumes that maximal word as an ordinary identifier.
[Actual dispatch](https://github.com/momota1029/yulang/blob/5000431825d0f1bb0aac32d4f765054f8a57eaa2/crates/yu-syntax/src/expression/operator_chain.rs#L263-L328)
subsequently handles `if` before bare Identifier in NUD. [Fixed field
admission](https://github.com/momota1029/yulang/blob/5000431825d0f1bb0aac32d4f765054f8a57eaa2/crates/yu-syntax/src/expression/tails/fixed_access.rs#L104-L172)
accepts the identifier in a contiguous, non-boundary field slot.
WordDispatch663 proves exact field admissibility for this already
acquired word, locally conditional on the real context. A lexical
identifier item is not proof that `if else` is an ordinary argument.
Conversely, a NUD-reserved spelling is not a reason to exclude `.if`
from a field with no effective operator match. This does not report an
actual full parser result for `.if`, a language decision, or a fixture's
actual operator environment. An entered recovery branch may later find
a successor; the proposition is about immediate recovery-free admission.
