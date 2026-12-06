# Rust CST comparison remaining

`Owner661.rs` is a **draft comparator, not a C661 Rust PASS**.
The C651 supervisor Rust comparison was read at its pinned revision.
It already gives the intended truth table for the eight exact entry
variants through separate present-node and recovery checks. This draft
additionally asks that the receiver, field tail, and ML argument be
direct children of the same original root-binding operator chain.
A missing zero-width node at the window boundary counts as a recovery.
A projection error does not count as an empty recovery list.

To evaluate in a Cargo-equipped environment, use a throwaway Rust 2024
package with its binary path set to this file and a path dependency on
`crates/yu-syntax` from
`5000431825d0f1bb0aac32d4f765054f8a57eaa2`. Run it with the sibling
`fixtures` path. Do not change the expected suite merely to fit a CST
shape: first inspect the actual ownership/recovery and record the reason
for any comparator correction. The first eight are exact independent C651
audit cases; the two upper examples come from the C650 audit originals.

The target is the explicit word/spacing/opaque-mode fragment, not all CST.
In particular, recovery from a malformed unrelated prefix may leave a real
terminal binding even when the pilot's incoming stack constraint excludes
the whole input. A separate scope classification is needed for such cases.
