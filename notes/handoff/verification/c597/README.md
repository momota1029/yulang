# C597: independent original-source framing and associated-type receipts

The scoped source result is implemented in the new SurfaceA2S1Frame*597
modules. Given original UTF-8 only, framing finds statement boundaries
without reading or printing a parsed statement. A single internal LF
remains part of its frame; two LFs separate frames, and a final LF closes
the source. Frame validity alone is deliberately not a grammar decision.

The combined source entry checks that the complete, ordered, original-root
tape and associated-child tape are exact. In the proven witness, identical
where-bearing impls have different original owner intervals; both where RHS
tokens rebase to owner-local 47..50, including the original single space.
In an independent same-width final-call edit, the child CST tape stays
identical but the old original-root tape is rejected.

## Reproduce the focused tests

- Integration c86329001bf87fb3d9283efadb07f925c7b97124; parent work
  df7d55076b512765e01d5b1e6bf756599153528a. Use official Lean 4.35.0,
  lean -j 1 --trust=0 -DwarningAsError=true, with the focused module closure.
- The archived Rust probe is the identical C596 test probe, not a production
  change. Copy it to crates/yu-syntax/examples/c596_file_probe.rs in a
  disposable checkout from the integration parser pins. Build on Rust/Cargo
  1.100.1 with cargo build --locked --offline -p yu-syntax --example
  c596_file_probe (fetch locked dependencies first if the cache is empty).
- Run replay-probes.sh with the built probe, C596 verification directory
  from the parent, the Lean binary, and this revision's FrameData597.lean path.
  It regenerates the included Lean witness from the real CST, creates the
  independent raw frame and combined-tape checks, and compares all recorded
  outputs. The run includes 100 original files (95 prior and 5 new). The
  five new originals are under new-fixtures/. Actual parser output has zero
  recovery, diagnostic and missing/error/invalid nodes on these inputs.
- C597Audit.lean.txt and C597Types.lean.txt are standalone check inputs
  (copy each to .lean). The whole Lake verifier is not run in this cycle.
