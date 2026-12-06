# I-137 C662: a header seal, and an observable owner boundary

This is a **pre-freeze** investigation. No executable equivalence with Rust
is inferred from a Lean model or from source inspection.

1. C661's exploratory operator line was inserted after `mod spare;`.
   The pinned `scan_header` instead stops at the *first* non-header root
   item. On these fixtures that first item is already `mod winner;`.
   The late edit is not a test that installed an effective operator.
2. Candidate scope: byte offset 0 begins exactly `mod NAME;\n`, where NAME
   is a nonempty ASCII word with letter head, and the comparator explicitly
   chooses the empty external syntax environment. The source predicate is
   checked using the exact input prefix reconstructed from the bundle and
   occurrence, not a supplied "no operators" flag. The chosen external
   environment is for the comparator, not a statement about project syntax
   imports. Rust must check actual header coverage and effective definitions.
3. The written seal is a character decomposition independent of the
   recognizer. Under this seal the pilot retains an identical ordered
   diagnostic and the same clean branch. These are Lean claims about the
   source envelope and pilot output, not a Rust-parsing theorem.
4. Distinguish direct CST parentage from existence of similar descendants,
   exact source-derived half-open byte ranges from guessed spans, and a
   successfully projected empty recovery list from projection failure. The
   comparator will preserve these distinctions and isolate two boundary
   axes: modifier position in the header, and field names from NUD keywords.
5. Do not count this cycle toward the frozen I-137 deadline. The bridge to
   a new same-owner report from the real executable parser remains a
   separate gate. I-134's final proposition is not fixed here.

## Implementation and guarantee map

| Layer | Executable | Independent condition / guarantee |
| --- | --- | --- |
| Scope | `readSeal`, `sealedInput` | One hidden original pack and the raw byte-prefix decomposition at offset zero. A leading use/import, comment, BOM or prior declaration is outside this envelope; eligible original fixtures begin with a direct module. This does not approximate all empty environments. |
| Original terminal | `owner662`, `predict662` | C661 source judgment, exact original UTF-8 reconstruction and three distinct spans of one word/token tape. Horizontal gap widths are preserved, even with multibyte text inside plain literal strings. No selected implementation is needed for these spans. |
| Geometry | `FitsTerminal662` | Receiver end touches the fixed-dot span exactly, field-to-argument gap is nonempty, and argument ends at the physical terminal boundary. All three windows return the exact bytes of one path and ordinal. |
| Observer | `compare`, `classifyObservation662` | A unique marked root binding, direct nested CST shape, expected byte windows, and no owned or incident recovery. Outcomes distinguish outside fragment, unavailable projection, missing owner, wrong windows, local recovery, and a match. An unavailable projection cannot count as successfully empty. |
| Diagnostic | `checkSealed662`, `combinedAudit662` | An independently written ordered fault sequence and its four original name windows. Availability of a parsed observation is checked separately. There is no parser observation assumed or manufactured by Lean. |
| Clean/inert | `resolved_exact662`, `unloaded_exact662`, `combined_audit_unread_inert662` | The whole old successful report stays the same. Under the inherited read/pack/roster hypotheses, replacing an existing unopened path changes neither prediction nor diagnostic verifier. |

The actual C651 original has a typed application under the new seal (not
just a boolean smoke test). Its predicted triple in bytes is checked by
the new runner and already had a separate byte-slice proof in C661.
The widened-gap relation preserves the original token grammar for any
horizontal padding, with explicit added size for a uniform pad. It
does not infer Rust equivalence for arbitrary tabs or layout.

### Verified scope

`replay.sh CHECKOUT LEAN_BINARY C661_CHAIN_OUTPUT FRESH_OUTPUT` rebuilds
the three new Yulang modules, one audit module and seven note-local
proofs, against the prior verified C661 focused graph. It checks all
fixture Git blobs, 39 audited declarations and 26 labeled runtime
checks (including a 27-case spacing matrix). Full Lake/Audit, real
Rust replay, Yulang2, and a general parser-to-written bridge are
not represented by this result.

Read [pinned Rust source review](source-review.md) and the
[supervisor replay request](../../questions/2026-12-06-i137-c662-parser-observation.md).
The [Rust runner](parser-comparator/README.md) is separate and unexecuted
here, so it does not enter any success count above.
