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

## Reusing the independent baseline, not claiming a second execution

The supervisor's eight observations were taken on the integration
snapshot `1258475ea30ce155b49846f96b4a588a854902c7` as well as on
the C651 published version. The integration snapshot used in C661
(`5000431825d0f1bb0aac32d4f765054f8a57eaa2`) has the same object IDs
at each of the following paths:

| Path | Git object |
|---|---|
| `crates/` | `46fd79f708469b731bd43a76e7e7fb74b92bab22` |
| `Cargo.toml` | `8588d03024bb13a5ec05b6f7a75761ec51ff79d2` |
| `Cargo.lock` | `41e3d443911bd760f75d7e06921d9cbca8304464` |
| `.cargo/` | `3bcee01182baf37a3d600c15d63b96dd7d717b28` |
| `rules/` | `e096d91b7b02a33950718febcecd02e1c1368c7f` |

The eight fixture blobs are also identical to those observations.
Comparison below combines **historical independent Rust runs** with the
**new C661 Lean runtime runs**, not a new Rust execution:

| Original entry variant | Rust: previous source probe | Lean C651 | Lean C661 diagnosis / old packet |
|---|---|---|---|
| Original | Call, no terminal recovery | Accept | Accept exact packet |
| No call | No call | Reject | Reject |
| Line comment | Comment, no call | Reject | Reject |
| Open preceding block comment | Comment, no call | Accept | Reject |
| Malformed `if else` | Structure requires recovery | Accept | Reject |
| Extra horizontal space | Call, no terminal recovery | Reject | Accept exact packet |
| UTF-8 prefix character | Call, no terminal recovery | Accept | Accept exact packet |
| Name with no selectable candidate | Call, no terminal recovery | Accept | Accept exact static packet |

No conclusion about the newly written same-owner CST projection, its
extra test variants, parser-wide equivalence, or broader lexical modes
follows from identical crate source alone. Run the owner comparator
independently before treating the scoped correspondence as frozen.

## Ownership and recovery checks to review next

The pinned [binding parser](https://github.com/momota1029/yulang/blob/5000431825d0f1bb0aac32d4f765054f8a57eaa2/crates/yu-syntax/src/declaration/binding.rs#L270-L297)
puts the body inside the enclosing binding. The [field tail](https://github.com/momota1029/yulang/blob/5000431825d0f1bb0aac32d4f765054f8a57eaa2/crates/yu-syntax/src/expression/tails/fixed_access.rs#L119-L137)
requires no grammar trivia after the dot in this path. The
[ML argument path](https://github.com/momota1029/yulang/blob/5000431825d0f1bb0aac32d4f765054f8a57eaa2/crates/yu-syntax/src/expression/operator_chain.rs#L858-L913)
uses nonempty leading trivia and emits the argument node in the outer
chain; the [CST reference](https://github.com/momota1029/yulang/blob/5000431825d0f1bb0aac32d4f765054f8a57eaa2/syntax-reference/ja/src/expressions/call-field-path-tails.md#L68-L82)
explicitly puts these children in source order. The
[fallible recovery projection](https://github.com/momota1029/yulang/blob/5000431825d0f1bb0aac32d4f765054f8a57eaa2/crates/yu-syntax/src/full_parse.rs#L244-L283)
lists three kinds. Reject a range intersecting the candidate or a zero-width
point at either boundary; do not silently drop missing-node evidence.
These are source-review anchors, not an independent run of the draft.

The draft now prints the owned receiver, field and argument ranges,
asserts the known physical coordinates for the original and shifted
variants, and separately prints the dynamic-operator control without
assuming an outcome. The control uses the same mutation tested in Lean.
For a pinned checkout with a local Cargo dependency cache:
`bash run.sh PINNED_PARSER_CHECKOUT PINNED_FIXTURES NEW_SCRATCH`.
The script verifies the Git tree and fixture blobs and uses offline Cargo
without altering the parser checkout. Its shell syntax was checked;
the Rust compile and execution were not run in C661.

The exploratory cases must not be conflated: the injected infix
heading changes the effective operator environment, whereas `.if`
changes only the position in which a word is seen. In this revision
[the field scanner](https://github.com/momota1029/yulang/blob/5000431825d0f1bb0aac32d4f765054f8a57eaa2/crates/yu-syntax/src/expression/tails/fixed_access.rs#L179-L227)
asks the [path-segment lexer](https://github.com/momota1029/yulang/blob/5000431825d0f1bb0aac32d4f765054f8a57eaa2/crates/yu-syntax/src/lexical/lexer.rs#L1203-L1214)
for a segment word; this is a reason to test whether `if` is still an
identifier after a fixed dot, not an observation that the entire Rust
body succeeds. Neither exploratory case makes an expected Rust claim.
