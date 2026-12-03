# C596: raw original associated-file decoder

Inputs pinned to integration/m1-final c86329001bf87fb3d9283efadb07f925c7b97124
and C595 work head fc4464e4c0b404ffff5c40fd5adff53ccaf8f3a7.
All listed Rust/config blobs are exactly the integration snapshots.
The test harness is outside production Rust. No changes to its parser.

1. Copy c596_file_probe.rs to crates/yu-syntax/examples/ in a disposable checkout
   pinned to the listed parser inputs. Use Rust/Cargo 1.100.1:
   cargo build --locked --offline -p yu-syntax --example c596_file_probe
   (an initial online dependency fetch is needed if the lock cache is empty).
   Run its executable on the 13 original fixture files, writing stdout to
   rust-file-tape.tsv and stderr to rust-file-raw.log, in sorted filename order.
   Separately, run on boundary/interpolated-body.yu with C596_CST_DEBUG=1.
2. From the two Rust output files, run emit_rust_rows.py and emit_rust_parts.py
   and compare with the committed Lean Rust-data modules. Build only the
   FileBoundary596 and FileRanges596 module closures with official Lean 4.35.0
   (-j 1 --trust=0 -DwarningAsError=true for direct checks).
3. Copy CheckFixtureFiles.lean.txt to a temporary .lean file, and run it with
   Lean --run, passing the path of this verification directory as an
   argument. It reads the original files from disk, not from a Lean printer.
   Output must match raw-file-readback.txt. Run C596Audit.lean.txt (renamed
   to .lean) as a regular strict Lean input for the declaration-level audit.

The hard-coded CST table is produced only by the actual Rust parser; the left
side decodes bytes with no CST input. For the 13 fixtures both sides agree on
all 163 root ranges/orders, 905 lexical atoms and 162 child receipts. Raw child
trivia is distinct from authored spans. The 13 inputs are not a proof of
equivalence to arbitrary real Rust CSTs. Interpolation is a separate concrete
limit. The standing fixed option-2 proposition, selected role, regular solver,
I-104 output timing, I-108/K2, and the S2 raw slot supply are unchanged.

## Added exact byte coverage and independent stress tests

FileSegments596 reassembles the entire actual byte payload from decoded owned
sources, separators and final LF, not from an external candidate or cached
text. FileBodySeparation596 proves that an authored associated-type origin
and its raw range must end before the quoted method body in the same impl.
In a real fixture, the where RHS and two substrings of the body have the same
bytes 'r, yet only the original where RHS owns that mark.

Run stress/replay-stress.sh with the path to the same Rust probe and the strict
Lean environment. It generates 81 independent plain-text programs on disk.
No expected Lean file or parser tape enters the source-only validator. Its
root/child/raw outputs are compared against the production CST, with checksums.
The five valid-but-outside-fixed-canonical-grammar inputs are kept apart from
the positive files; their Rust parse is clean, but the canonical decoder
intentionally refuses them. No production grammar or design contract changes.

## Candidate versus entry point

A padded decimal lexically reads to the same natural number, but the original
byte width may differ. Duplicate declarations also can produce provisional
lexical rows while violating binding. The final entry has both checks. Two
small raw controls parse losslessly in the production parser but are refused
by the canonical file entry. Run the candidate/CheckCandidate.lean.txt script
as a copied .lean input with the verification root argument. The focused
aggregate suffix separately checks the exact ten new public audit entries.
