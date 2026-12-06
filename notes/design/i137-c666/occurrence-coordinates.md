# Bounded occurrence coordinates and record reservation

The exact reference is `crates/yu-syntax/src/structural_diagnostic.rs` at blob `a125d90461f9b9e2f5b8227787bc75d234fc7649`. Lines 295 and 348 cast ancestor indices, while lines 425–432 reserve the record ordinal and use checked conversion on the final child index. Separate root ordinals are assigned around lines 276–283; this model does not conflate their numbering with record ordinals.

For arbitrary supplied paths whose every ancestor index fits in 32 bits, a successful modeled observation recovers the parent path and checked last child uniquely. Reserve failure is independent of the final child range. The synthetic controls at the arithmetic limit delimit the theorem: the checked final field does not itself certify the ancestor bounds. No oversized CST was constructed, no claim of reachability or actual parser behavior at the limit is made, and no Rust code is changed.

Replay against the exact Rust source blob and Lean 4.35.0 for nine strict declaration checks and eight local controls.
