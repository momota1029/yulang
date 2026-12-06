# C664: node keys and sibling occurrences are not interchangeable

At pinned integration `5000431825d0f1bb0aac32d4f765054f8a57eaa2`,
[`full_parse.rs`](https://github.com/momota1029/yulang/blob/5000431825d0f1bb0aac32d4f765054f8a57eaa2/crates/yu-syntax/src/full_parse.rs)
has blob `e6573b9469b45c38c7d802d012520ec8bbf9c90b`. The public key compares the parse brand pointer,
the green allocation pointer and the node start offset (lines 114–164).
The Rust source test at lines 470–493 explicitly gives two distinct
zero-width children the same key. The separate public recovery `path()`
is the chain of kinds, not a child-index address. Direct-root ordinal and
recovery ordinal are distinct fields.

The focused, abstract Lean proof `sibling_key_eq_iff` assumes siblings
share a brand and the later start is the sum of the earlier start, earlier
width and intervening node/token widths. It proves their keys equal iff
their allocation agrees and every consumed width is zero. An indexed
occurrence can distinguish such siblings, and a positive intervening
width rules out equality. `foreign_brand` proves brand separation, and
`common_shift_iff` proves simultaneous coordinate translation preserves
equality for abstract keys, not that parsing edited bytes preserves
allocation, brand or recovery identity.

Replay: `lean -j 1 --trust=0 -DwarningAsError=true Identity664.lean`
(Lean 4.35.0). This is an abstract local identity check, not a Rust
execution, full parse proof or I-137 freeze.
