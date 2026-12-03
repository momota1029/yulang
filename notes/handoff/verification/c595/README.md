# C595: replaying authored associated-output CST receipts

This packet is a record of concrete canonical source fixtures, not a proof
about the implementation of an arbitrary parser or about resolver acceptance.

1. Use `integration/m1-final@c86329001bf87fb3d9283efadb07f925c7b97124`.
   Each path in `parser-source-pins.json` has its Git blob SHA-1. The exact
   187 pinned files cover this package's restored Rust sources, manifests
   and the lockfile. Cargo.lock SHA-256 is
   `77a917533f7cc4a7329318ee6b1d71bd2adeaa1a9418eb9883db20a75bc2f06c`.
2. In that disposable workspace put `c595_origin_probe.rs` in
   `crates/yu-syntax/examples/`. With Rust/Cargo 1.100.1 run
   `cargo build --locked -p yu-syntax --example c595_origin_probe`.
   This does not edit or rebuild the compiler integration. From this data
   directory run the resulting executable in this exact order:
   ```sh
   c595_origin_probe fixtures/seed-capture.yu fixtures/stone-release.yu \
     fixtures/closed-match.yu fixtures/same-head-mismatch.yu fixtures/keep-rec.yu \
     fixtures/inspect-rec.yu fixtures/ambiguous-output.yu fixtures/spare-no-impl.yu \
     fixtures/spare-wrong-head.yu fixtures/spare-right-head.yu \
     fixtures/unicode-before-owner.yu fixtures/duplicate-parent.yu \
     > rust-new.tsv 2> raw-new.log
   ```
3. In a Lean workspace with the C595 modules already built, copy
   `Export595.lean.txt` to `Export595.lean` in a scratch copy of this
   directory; `lean --trust=0 --run Export595.lean` generates the fixtures
   and `lean-origins.tsv`. Use
   `python compare595.py lean-origins.tsv rust-new.tsv`.
   Each ordered row checks the file, physical top owner ordinal/type/span,
   site, node kind, immediate CST parent kind, enclosing tracked ancestor
   span, authored span and single-line token spelling. Raw coordinates are
   separate `RAW` rows in the parser log.
4. `emit_cst_lean.py rust-new.tsv <out>` and
   `emit_raw_lean.py rust-new.tsv raw-new.log <out>` regenerate the two
   C595 Lean evidence modules from actual Rust data only. Each equality
   uses ordinary kernel `decide`. The strictly checked proofs refer to the
   canonical authored byte extraction, not to a hand-copied cursor.
5. Both dedicated Lean audits run under `--trust=0 -DwarningAsError=true`;
   use the exact source bytes of the GitHub work commit. The whole-file
   S1 gate checks canonical round-trip, ordered unique site keys, original
   payload and all raw spans. It is not the inference layer's file gate
   and it does not accept external inference packets.

The raw `TypeExpression` at a named where RHS contains one ASCII space
that does not belong to the authored token itself. Roles and result
names can otherwise have identical lexical text. The duplicate-parent
control and the prior-body Unicode substitution test use separate files
and preserve original owner ordinals. No recovery, missing nodes,
diagnostic, K2 or runtime-checker claims are extrapolated beyond these
canonical source inputs.
