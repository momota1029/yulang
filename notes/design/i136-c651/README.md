# I-136 C651: diagnostic occurrence in the original file

Authoritative input: I-136 and the independent C650 audit on integration
1258475ea30ce155b49846f96b4a588a854902c7. Work base is the completed C650
tip b14bd0375b5e862d35ba4d0ad26191a961ab1553 plus the new heartbeat.
The completed C650 snapshot and its freezes are not edited.

| Executable guard or result | Independent written condition or conclusion |
|---|---|
| Diagnostic-only guard after a nonempty old static scan; no call lookup or dispatch is performed there | A method fault from the retained loaded lexical roster AND a real written occurrence at the terminal call window. Fault-free resolved route is unchanged. |
| Entry path and terminal ordinal | Retained C650 lexical pack derives the entry and its two-line terminal block. The call window is made from the canonical block's original byte offset, producer length and terminal end. |
| Unique original path, nonempty half-open window, bounds, UTF-8 spelling | WindowInOriginal on the original byte array and round-trip text. Not the repacked projected file or a caller-supplied screenshot of a line. |
| Canonical binding/method spelling, two ordinary argument positions, receiver forms | Written consumer line uses the retained lexical readers and exact canonical respelling. Receiver is a C649 ordinary expression, field literal or companion nominal value. The latter does not require that a companion member exists. |
| Fault packet, declaration windows, order, multiplicity | C650 loaded written roster and independent method fault relation; the same exact canonical static packet is used, without an additional output field. Occurrence validity is a written condition on the already supplied path/ordinal. |
| Successful resolved packet | StaticScopeWritten reads all loaded static blocks, including permitted private child impls; SourceWritten645 reads the visible projection. Existing result, trace, election, rejection and wire semantics are unchanged. |

The outer quantifiers of `ScopedDiagnosticOccurrenceI136651` are the original UTF-8 file bundle `files` and occurrence `q`. Its first clause additionally takes a local `PackedEntry` `p`, a `LoadedMethods` roster `s` and the premise `StaticWritten files q p s`. The input-only corollary `input_only_iff651` places these witnesses under existential quantifiers, so callers supply only `files` and `q`. No candidate, chosen impl, diagnostic or wire is supplied as a checker input. The diagnostic
judgment does not invoke lowering, the executable checker, or an election.
The old statement did not require the diagnostic occurrence and remains
true; the old accepted no-call diagnostic refutes a stronger occurrence
claim, not the frozen C650 statement.

## Deferred: loaded declarations outside this packer

The inherited same-band packer rejects roles declared in a child and child
impls without a visibility word before the scan starts. It does not yet
check all declaration forms of every loaded child as required by
[spec §6.2](https://github.com/momota1029/yulang/blob/1258475ea30ce155b49846f96b4a588a854902c7/spec/06-roles.md#L73-L75). See the
[independent C650 audit §7](https://github.com/momota1029/yulang/blob/1258475ea30ce155b49846f96b4a588a854902c7/notes/design/supervisor-audit-2026-12-05-c650/README.md#L91-L97).
The occurrence change does not extend that envelope or change file-level
language semantics outside this pilot.

## Independent audit and the I-137 follow-up

The C651 diagnostic predicate reads the canonical isolated UTF-8 line, not the lexical state from earlier bytes or the actual parser's recovery status. The [independent audit](https://github.com/momota1029/yulang/blob/5000431825d0f1bb0aac32d4f765054f8a57eaa2/notes/design/supervisor-audit-2026-12-06-c651/README.md) shows two false positives (an open preceding block comment and the malformed `if else` argument), and a canonical-spacing false negative. These are gaps relative to real source parsing; they do not negate the frozen theorem about its stated isolated-line relation. I-137 tracks the replacement guard separately.
