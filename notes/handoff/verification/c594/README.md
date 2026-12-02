# C594 associated-output parser fixtures

These fixtures come from the authored, located Lean grammar in
`GeneralDeclarativeI65I74SurfaceA2Actual594`. They exercise syntax only.
A semantic mismatch or a semantic rival is still grammatical and should
have zero recovery. K2 and permission to release an output are not Rust
parser results.

- Rust source pin: `integration/m1-final@8150940f982428305ceb9ed388803b09236bbd46`.
- Exact local restoration: 104 pinned blobs including both parser crates,
  workspace / xtask sources and the lockfile, each verified by Git blob hash.
  Actual `Cargo.lock` SHA-256:
  `77a917533f7cc4a7329318ee6b1d71bd2adeaa1a9418eb9883db20a75bc2f06c`.
- Rust and Cargo 1.100.1. The older Debian 1.85.1 hit the compiler's
  unsupported let-chain feature before any parser run; using the current
  stable toolchain solved that setup issue, without editing parser sources.
- In a disposable checkout of that pin, copy `c594_assoc_probe.rs` to
  `crates/yu-syntax/examples/c594_assoc_probe.rs` and run
  `cargo +1.100.1 build --locked -p yu-syntax --example c594_assoc_probe`.
  Then, from this artifact directory, invoke that checkout's
  `target/debug/examples/c594_assoc_probe fixtures/*.yu`.
  Use the explicit order in `parser.txt` for byte-identical output.
- `parser.txt` contains the retained lossless Rust CST check: 7 fixtures
  and 7 direct `TypeNamedArgument` children of `TypeCallTail`, no
  Missing, Error or Invalid nodes, no structural recoveries and no
  diagnostics. The check tracks the exact enclosing declaration byte
  (not just its kind). A RHS node can retain a leading space; its trimmed
  source range must still match exactly.
- `lean-spans.tsv` records separate Lean positions (fixture, part,
  declaration start byte, start and exclusive end byte). Run
  `python c594_compare_spans.py parser.txt lean-spans.tsv` to compare the
  two readings. The 87 exact owner/span records include associated RHS,
  named where expected field, and method RHS. This is not a general
  Rust/Lean parser-equivalence theorem.
- Negative control: replace the parent's `type out = 'r` with
  `type out =` in a copy of `seed-capture.yu`. The same parser reports
  one Missing node at 333..333, one projected recovery, and one diagnostic
  (probe exit 1). Do not confuse this syntax negative with the grammatical
  semantic mismatch fixture.
