# C653: original covariant row, ordinary port, and plain-role election

Status: pre-freeze working slice. Nothing from I-134 is counted toward the
three-cycle frozen-proof deadline yet. This does not modify any prior
frozen declaration or Yulang spec.

| Bound/guard | Hand-written source or meaning |
|---|---|
| Path, direct load and terminal occurrence | `EntryReadWritten` and `CallWritten`: actual last two-line block and ordinal, exact string and original byte window. |
| Constructor, declaration, callback | `ArgumentWritten`: unique lexical bindings in the written prefix, all cited by the original call, in order. |
| Effect | `OperationWritten` plus `OperationBefore`, exactly one directly declared operation of a non-parametric family, or pure. Tag/window checks distinguish the source annotation from the actual effect seed. |
| Role head inventory | `HeadWritten`, `RosterWritten`: ordered list of all recognized loaded heads of the row nominal; private heads remain in the inventory. |
| Kind and polarity | `FreshHead` prevents a same-head value/row spelling collision in this slice. Same spelling in two independent declaration scopes is not an error. `makeReceipt` reads a row-kind positive position, not an ordinary second value. |
| Row edges | Seed lower-bounds source; source/argument identity is bidirectional and head/binder identity is bidirectional. Argument → head alone is the covariant comparison; no reverse edge. |
| All row assignments | `original_row_family_exact`: exact lower/upper containment and consistency only when the *tagged original windows* agree. Arbitrary distinct envelopes for distinct head anchors are permitted. |
| Plain election | `OriginalPlainElectionWritten`: actual entry and direct loads, canonical entry role headers, all target child rows checked, original plain receiver read, written eligibility and cycle inspection. No projected result consulted. |
| Plain scope | Child target binary impl must be a row head with a direct canonical string body, no where clause or associated outputs. Plain binary impls at the entry root and ordinary second-position target impls are outside this prototype. Root atom branch sees a unique enum in the entry. Recursive first shape records an **original block ordinal**, not a projected graph node ID. |
| K2, no match, keeper, ambiguity | `plain_election_exact`: root or first-input visit cycles precede all selection. Private rows not offered in election. No predicate on actual row feasibility or output is used to select a candidate. |
| Guard separating shape projection | Marker collisions and cross-kind same-head spelling are distinct scope failures, not no-match. Test shows an ordinary 'generic second binder can keep the shape projection while offering no original covariant row. This is not a general-language rejection rule. |
| Actual keeper cross-read | Legacy C651 resolved role wire is used only within its own projected environment. To make an original mixed packet, uniquely rejoin the selected original visible header by path, ordinal and window; independently check first receiver, first pattern, left/right argument spans and the expected second sentinel. |
| Left and row output | `runMixedWire` contains three ordinary equality edges for position 0, original first receiver/first pattern windows, and original tagged row graph. The synthetic second ordinary port is not retained. |
| All models of the output | `mixed_wire_models` and `mixed_wire_extension_exact` identify all value and row assignments for that emitted packet. `exact_elimination_of_surrogate` proves all kept-value models are exactly restrictions of some old full four-plus-four value model, not merely that a single witness exists. |

The original election checker covers a **plain-role slice**, not general
Yulang. It does not reprove the old full static/producer/where semantics.
The keeper output's old producer and release evidence still comes via
the C651 shape adapter and source cross-read. In particular, a direct
complete original checker with independently reattached dictionary and
physical wire for every case, or a theorem equating both full election
bounds across all supported bundles, is not claimed. No complete I-134
frozen statement, Rust, parser-completeness, language-wide K2, or
integration result is claimed.

## Readback-and-replay

`replay.sh` uses the official Lean binary and verified C652 objects. It
rebuilds the focused new modules and audit into a new directory, checks
the independent small lexical example against the included original UTF-8
files, and repeats current plus previous runtime controls. It does not
claim a whole repository build. The small lexical fixture checks
`SourceIngress` only; the fuller C652 release/dispatch files are run as
runtime controls, not represented as applications of a full I-134 theorem.

`runDirect` also composes the original plain election and output without
running the shape adapter: for a keeper it certifies the selected
literal body, first ordinary receiver and first pattern in the original
bytes, and emits a direct tagged graph. Other verdicts are explicit and
have no dictionary. `direct_result_exact` is independent of the old
projection and proves both directions on this restricted direct branch;
`direct_result_models` composes its computed wire with all-model
correspondence. A result from this direct branch is still not a full
source-level *typed legacy producer* certificate. It is a statement about
a structurally read original receiver and method head inside a limited
scope, so no extension to general provided bodies or to where-derived
outputs is implied.

### Typed supplement

- `original_prelude_exact` checks the original release prefix and proves
  both directions for its typed producer, single projection, read and
  fresh graph. It uses the established C629 semantics on the exact
  retained prelude, omits only lexically checked row-source blocks and
  separate binary role declarations, and does not introduce a synthetic
  row atom. The producer and both child impl/role holders can be read
  back into their original entry blocks.
- `typed_plain_exact` combines that original prefix with the direct
  literal consumer and explicit plain-role election. The result is
  invariant when the original recursion ordinal is replaced by the
  recovered graph node. This is not the full inherited static decoder:
  imported producer enums, general mixed ordinary/row heads, full
  where and associated-output dictionaries, and comprehensive static
  diagnostic outputs are not treated by this theorem.
- `original_where_exact` and `where_election_exact` give a separate,
  exact original-source where-clause read and value-capture K2 layer.
  An eligible clause's reached value input takes precedence; named
  output is not an input, a row binder cannot be used as a value there,
  and an ordinary structural miss cannot supply a where return.
  This layer has not yet been composed with the typed plain dictionary.
- `PlainSmall.lean` applies both directions for an actual small original
  **direct/structural** `.yu` bundle; its original method body and
  emitted value edges are checked by reduction. That small fixture
  does not establish a typed producer. The typed producer + consumer
  uses the richer C652 bundle in runtime tests.
