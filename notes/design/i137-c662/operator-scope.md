# Conditional fixed-dot conflict with an active suffix

This is a local source-derived decision, not a run of the pinned Rust
binary. Composite parser behaviour and reachability remain unobserved.

1. In the pinned Rust [fixed-dot reader](https://github.com/momota1029/yulang/blob/5000431825d0f1bb0aac32d4f765054f8a57eaa2/crates/yu-syntax/src/expression/tails/fixed_access.rs#L200-L228),
   after the dot an ordinary word can be collected by the LED payload
   scanner. This happens before falling back to a plain identifier in
   [lexer.rs](https://github.com/momota1029/yulang/blob/5000431825d0f1bb0aac32d4f765054f8a57eaa2/crates/yu-syntax/src/lexical/lexer.rs#L140-L208).
2. If its name matches a **suffix-only** active operator (for example
   an installed definition of render), the [decision table](https://github.com/momota1029/yulang/blob/5000431825d0f1bb0aac32d4f765054f8a57eaa2/crates/yu-syntax/src/lexical/operator_scan.rs#L279-L332)
   has suffix in all four columns. The value-start probe cannot change
   that row. The right identifier boundary for render followed by a
   space is not another identifier character.
3. A suffix item is a boundary for [fixed access](https://github.com/momota1029/yulang/blob/5000431825d0f1bb0aac32d4f765054f8a57eaa2/crates/yu-syntax/src/expression/tails/fixed_access.rs#L119-L148),
   rather than an identifier field. In particular, even the exact same
   original bytes needn't imply the same local field-admission state
   if the **selected environment** can change. In the empty-table row
   the dynamic scanner supplies no operator.

The Lean note translates just the finite table and proves the two rows
for all spacing and successor bits. The verification script compares its
64 cells and the two LED masks with the pinned Rust source; it is not a
Rust executable comparison. Whether the early declared or deliberately
imported named suffix actually establishes those premises at the same
full root binding is for the independent parser observation. Do not
discard the original source-attachment proof or make a language-design
decision based on this fragment.
