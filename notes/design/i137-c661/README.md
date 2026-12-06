# I-137 C661: original prefix, one written call, and unchanged static packet

Authoritative inputs: I-137 at integration
`5000431825d0f1bb0aac32d4f765054f8a57eaa2`, C660's completed handoff,
and the independent C651 audit at that integration revision. No frozen
artifact is edited. Provisional scope; no freeze until the exact written
judgment and its relationship to the real parser have been checked.

| Layer | Independent source duty | Implementation criterion |
|---|---|---|
| Authorship | The unique original UTF-8 entry at the requested path and terminal ordinal supplies the original half-open window. Neither the window nor a packed entry is a caller input. | Use C650 lexical packing only to derive the anchor. Read the original file through that path again. |
| Incoming lexical state | Original source, from byte 0, ends immediately before a root-level physical line in ordinary code, not inside a comment, literal or enclosure. | Follow nested ordinary block comments, line comments, plain quoted literals and grouping; refuse unsupported opaque modes instead of treating them as code. |
| The call itself | A single binding body contains the receiver, written field tail and its matching, recovery-free first ML argument. The two are not independent nodes somewhere on the line. | Independently tokenize the terminal envelope and match complete expression shapes; no recovery. Do not treat contextual control words as the pair of plain identifiers in this fragment. |
| Spacing | One or more horizontal spaces/tabs at the envelope's gap positions. No layout or same-token reinterpretation. | Keep byte coordinates original and recognize gaps without rewriting the entry. |
| Diagnosis | Neither a candidate nor successful resolution is an input or a prerequisite; retain the exact ordered old fault packet and all original token windows. | Guard only the static-rejected result of C650, preserve the clean resolved route. Verify both the producer and submitted packet checker. |

Initial lexical envelope: UTF-8 source, plain quoted strings (non-interpolated,
no multiline quoting), ordinary `//` and nested `/* */`, and ordinary
parentheses/braces/brackets. Ordinary line-doc markers can be skipped linewise;
block doc/Yumark fences, apostrophe-bracket regions, rule strings and raw or
interpolated strings are initially out of scope, not secretly treated as
root code. A byte offset and line text alone are insufficient even if format
and total file length agree. The executable guard must be linked to a
separate written relation before fixing the final `Prop`, and implementation
limits must not be confused with parser rejections. No language design
decision, changed clean results, or parser-wide parity is asserted.

## Published prototype and its limits

- `Yulang.I137C661Prefix.root_exact` (the theorem is in namespace
  `I137Prefix661`) relates its executable prefix scan to a separate
  trace of stack transitions. A line start inside an ordinary unclosed
  comment or group is not borrowed. An input with an unmatched ordinary
  enclosure is outside this pilot even if parser recovery could later
  reveal a root statement. Dynamic operators or the full behavior of
  special opaque regions are not accounted for here.
- `I137Terminal661.tokenizer_exact` and `written_line_exact` relate
  the maximal character runs to an independent inductive written-token
  relation and the bounded one-call syntax. The receiver, field tail
  and first argument belong to the same statement shape; reserved
  control expressions, implicit recovery and arbitrary layout are not
  substituted for a plain-words argument. Names are the inherited
  ASCII-letter subset, narrowed to plain words for this prototype;
  this is not a new reserved-word rule for Yulang.
- `occurrence_exact` quantifies only over the original bundle and
  original occurrence; lexical packing and physical prefix/line
  round-trips are derived, not supplied by the caller. The terminal
  LF and one complete last line are required.
- `diagnostic_written_iff` preserves the exact prior sequence.
  `OrderedFaultsWritten` is independent: within each implementation,
  a missing method (if any) comes first and written unexpected methods
  follow in owner order; batches follow the loaded implementation
  order. Token windows are checked against their original input files.
- `input_produces_checked_report`, and separately
  `accepted_has_written_report`, are candidate source-level directions.
  The clean route has its exact C650/C651 result and wire unchanged.
  An existing unloaded file can be replaced without affecting either
  route, under the old original-load premises.

The pinned [fixture blobs](fixtures.sha) are the supervisor's exact
C650/C651 files. The old replay was also rerun. New Lean controls accept
the original, wrong-candidate variant, additional horizontal spacing at
the already designated gap, and both historical upper examples. They
reject the open block-comment and `if else` cases and reject submission
of their previous exact packet. Additional checks include the same
offset/length/terminal line with `//` in place of `/*`, nested blocks,
quotes inside a comment and comment-like bytes in a string, no call,
wrong ordinal/path, UTF-8 offsets and an unread byte replacement.

[Focused logs](../../handoff/dots-cycle-661-focused-replay.txt) and a
[changed-path diff gate](../../handoff/dots-cycle-661-verify-lean-no-build.txt)
are separate from whole-checkout verification. To replay the candidate,
run `replay.sh REPOSITORY LEAN_BINARY VERIFIED_C651_OBJECTS FRESH_OUT`
with official Lean 4.35.0 and the strict object output of the pinned
C651 public replay. All frozen C651 sources and the production Rust
route stay unchanged. [CST comparator](parser-comparator/README.md)
is a draft, not executed here. Real-parser correspondence is not proved
in general; the I-137 proposition and three-cycle count have not been
fixed. I-134's final freeze stays pending.
