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

## Literal application and ordered contrasts

The kernel checked `exact_original_diagnostic661` for the exact frozen
C651 audit bundle and its original ordinal 21. The C661 witness reads
the original prefix as 67 physical lines, combines the traces only
across physical LF seams, reconnects the old verified block partition,
and checks both fresh physical UTF-8 slices. There is no whole-input
kernel evaluation assumption and no prepared lexical state provided by
the caller. `actual_prefix_size661` proves the prefix length 1145.
The auxiliary `Reframe661` is an audit-only alias of the frozen locator
to expose its already-existing text projection to the kernel; no
production parser or frozen artifact changes.

Separately `same_position_opposite_boundary661` shows that, after any
root-valid LF prefix, the equal-sized `/*` and `//` variants change the
incoming state despite identical terminal coordinates. Independent
written-token witnesses prove the malformed and spaced terminal
contrasts. The old membership-only relation admits a duplicate of the
actual fault; the new independent sequence relation does not, by
`exact_duplicate_boundary661`. A real-source two-extra-method contrast
returns the missing signature first, then the two extras in their
written order, and rejects the reversed packet.

[Supplemental strict replay evidence](../../handoff/dots-cycle-661-literal-replay.txt).
Run `replay-literals.sh REPOSITORY LEAN_BINARY VERIFIED_C661_OBJECTS FRESH_OUT`
after the canonical candidate replay. The written-relation and exact
application proofs are kernel checked; the four additional tests check
exact file bytes and a multi-fault packet in the executable Lean runtime.
Those are separate evidence from the previous independent Rust results.

## Physical ownership bridge for the next parser comparison

`physical_owner_witness` derives a partition of the **original**
characters, including exact gap widths, into the receiver, field and
argument owned by the same binding. `one_call_three_windows` places
those three nonempty UTF-8 pieces back onto the same original path and
ordinal; none is a printed reconstruction of a lowered expression.
For the exact independent original, `audit_three_original_windows661`
proves receiver `[1157,1180)`, field `[1180,1187)`, and argument
`[1188,1202)`. The draft comparator now checks these distinct spans
(and the shifted ones on variants) in one Rust tree owner. It remains
unexecuted here.

`terminal_pair_unique` proves a terminal line containing no LF has a
unique actual preceding LF seam when both decompositions come from the
same original path. The proof reconstructs the full original bytes from
the slices, then uses physical LF, rather than choosing whichever byte
window yields a plausible spelling.

[Ownership and terminal-seam verification](../../handoff/dots-cycle-661-ownership-replay.txt).
Run `replay-ownership.sh REPOSITORY LEAN_BINARY VERIFIED_C661_LITERAL_OBJECTS FRESH_OUT`
after the supplemental replay.

## Exact negative application and remaining operator scope

For each exact authored open-comment and malformed-argument entry,
`no_diagnostic_for_open_comment661` and
`no_diagnostic_for_malformed_argument661` reject **every** proposed
static diagnostic at original path and ordinal 21.
`no_static_return_exact_mutations661` excludes a static diagnostic from
the executable entry as well. The proof uses uniqueness of the actual
terminal LF seam, so it does not rely on a prepared guard success or
a guessed offset. The entire constructed bundles are byte-compared
with the original independent audit fixtures; the old pilot accepts
the old packet, and the new Lean runtime returns none for both.
`spaced_original_source661` constructs the written occurrence for
the exact spaced entry and the executable Lean test retains the original
packet. Run `replay-rejects.sh` after the ownership replay.

One explicit boundary remains. Inserting a local
`pub infix (released) ...` heading before the declarations gives a
new source that the un-narrowed candidate still diagnoses. This is a
Lean scope-control observation, **not a reproduced Rust mismatch**.
The Rust `parse_file` implementation
[combines external and local header operators](https://github.com/momota1029/yulang/blob/5000431825d0f1bb0aac32d4f765054f8a57eaa2/crates/yu-syntax/src/full_parse.rs#L402-L427),
so an empty external environment alone cannot settle this probe.
The optional `OperatorEnvelope661` variant conservatively refuses
explicit declaration-looking prefix lines, leaves the clean route
unchanged, and passes the 20 prior runtime controls under that extra
restriction. It does not prove absence of all active operator definitions
or coverage of all valid source, and it is not applied to the canonical
prototype or production parser. Run `replay-operator-envelope.sh` for
the two boundary checks and rerun suite.

[Rejection and scope-envelope logs](../../handoff/dots-cycle-661-rejection-replay.txt).
The actual parser scope still needs a choice and comparison; no freeze.

The second exploratory boundary is contextual names. The published
canonical prototype excludes `if` from the ordinary word set in all
of its slots. It therefore also excludes the otherwise unchanged
original ending with `).if (cobalt::blue)`. The source suggests the
fixed-dot field slot may accept this spelling, separately from the
expression slot which must reject `if else`. The optional reader in
`NameSlots661` separates the two written relations and proves these
contrasts in Lean; it does not change the canonical entry or declare a
new language-wide rule. The Rust draft prints this fixture's outcome
when run. See [name-slot evidence](../../handoff/dots-cycle-661-name-slots-replay.txt)
and `replay-name-slots.sh`.

A further same-coordinate quote control appends an unmatched quote before
the terminal line. Its complete source has the same length and selected
terminal bytes as the open-block-comment control. C651 accepts the
isolated-line packet, and C661 refuses the out-of-envelope quoted
prefix. This is a supplemental Lean check, not an independent Rust
observation. See [next audit checklist](NEXT.md) for the scope gates
still required before selecting a fixed proposition.

`AddressUnique661` strengthens the same-input provenance check:
two admitted terminal partitions of one original path share their
physical lo/hi, and two accepted static submissions on that path
cannot cite different ordinals. The latter is an old-pack fact from the
same original entry and terminal rows, not an added premise on callers.
[Address proof audit](../../handoff/dots-cycle-661-address-replay.txt).
The unchanged C651 public focused source was also rebuilt in new C651
objects against its verified C650 base and reran its frozen, original
and legacy controls. This is separate from rebuilding the complete
C661 Lake/Audit roots, which was not done.

To replay the complete **focused** C661 chain from fresh output
directories, run `replay-chain.sh REPOSITORY LEAN_BINARY
VERIFIED_C651_OBJECTS FRESH_OUT`. The combined audit deduplicates
declarations reused across the later scripts. The literal stage in
the current tree also prints the shared-prefix lemma added with the
exact rejections, so its expected count is now 13 rather than the
12 recorded at the earlier literal checkpoint. This does not expand
the verified scope to whole Lake, Rust, or Yulang2.

The complete focused chain was rerun from the GitHub source snapshot
`1de032f19f9e3e9e6526e181b81923ea8b1ba5f5` against freshly rebuilt
C651 focused objects. All stages exited 0; 52 distinct declarations
passed the standard-axiom check.
[Combined readback log](../../handoff/dots-cycle-661-chain-replay.txt).
