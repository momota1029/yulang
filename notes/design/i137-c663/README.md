# I-137 / C663: separate grammar gap, line boundary, and field/tail choice

The preceding C662 observer is not a proof of the Rust parser. This packet
checks a smaller bridge from the physical bytes in a horizontal gap to the
ordinary tail choice in the pinned Rust source. It also models the
distinction between source-only physical observation and the Item's logical
indentation. No language change or final I-137 proposition is selected.

The main data are (1) ordinary trivia parts, (2) a logical indentation
state, and (3) a projected tail payload. The separately stated local
judgment distinguishes application with no gap from ML argument with
ordinary trivia. The proofs quantify over every horizontal run, not the
finite grid in C662. This branch is entered only after preceding boundary,
nesting, contextual and dynamic-operator choices have been resolved.
Ownership/recovery on the entire CST is still a different obligation.

## A difference the old prefix pilot missed

In the pinned ordinary string scanner a backslash followed by a quote
consumes that quote as an escape target **only** when the next byte is a
second quote. Otherwise, the scanner emits a missing escape target and
leaves the first quote for the ordinary close. The C661 prefix scanner
instead accepts the first quote as the escape target in either case.
E.g. the small body byte sequence `5c 22 78 22` ends its old pilot string
at byte 4, while the production branch leaves the suffix `78 22` after
closing at byte 2, with a missing target. A Lean test checks the two local
models and a full *prefix* contrast; the original C651 frozen theorem is
unchanged and is not refuted by that test.

The refined prefix gate reads the original string, requires the extra
quote for the direct escaped-quote case, and excludes Unicode escapes
and dash-doc spelling where this small model cannot reconstruct the
production context. Normal-string text, simple escape, quote-close are
an independent spelling relation. The forward proof takes any scoped
prefix traversal that leaves an already-open normal string and identifies
the first valid close, same raw suffix and prior stack. The reverse works
for this scoped string-body judgment, not for the entire parser. A byte
prefix rejected by this gate can still be valid Yulang (e.g. a doc).

## Gap and scope

- Within ordinary logical trivia, an inline nonempty run of ASCII spaces
  and tabs before LParen is ML separation under `MlMode::All` after earlier
  stops/recovery have returned false. The empty run is an adjacent call,
  not an ML argument. Logical newlines at the same baseline return to the
  owner. A nonempty comment-only gap is not adjacency.
- An LF inside a block comment changes the raw source-only layout view,
  but is not itself a newline token in the Item fold. The byte slices
  `/* 日\n */` distinguish these observations for every baseline in the
  local model. One bare CR is a logical newline without a physical LF.
- For any originally authored terminal tape already produced by C662, its
  separator is exactly one positive-width horizontal run, and the original
  argument slice starts with LParen. The proof composes that evidence with
  local dispatch rather than trying more finite space counts.
- The new guard re-reads the original prefix internally. If it retains
  the source prediction, the three original windows and their geometry
  are the same. It makes a conditional statement about the passed
  retained observation, not the authenticity of Rust acquisition.

## Exact source and running the checks

Pinned integration: `5000431825d0f1bb0aac32d4f765054f8a57eaa2`.
Use [Rust hashes](rust-blobs.txt) and [source ledger](source-ledger.md).
The archived C661 fixture and actual added variants are named and fixed in
[runtime-fixtures.sha](runtime-fixtures.sha). No Rust binary is run here.

    bash notes/design/i137-c663/replay.sh CHECKOUT PINNED_YU_SYNTAX_SRC LEAN_BINARY VERIFIED_C662_CORE_OUTPUT EMPTY_OUTPUT

The C662 core output is the `core` directory produced by the earlier
[replay-current.sh](../i137-c662/replay-current.sh). No entire Lake build
is needed for this focused replay. In the current fixture mutations that insert an
entire extra binding or a doc line, the earlier exact bundle pack already
fails. The old/new difference is observed at the prefix gate only on
those five tests; it is not evidence of a full C662 diagnostic error.
The canonical file, original controls, UTF-8 and horizontal tab tests
are run through the full prediction entry. The new I-137 statement
remains unselected; no language design, position policy or Rust behavior
beyond the source audit is being fixed.
