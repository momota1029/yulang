# Ordinary nested block-comment body, after the opening marker

The Rust source review and the proofs here address only an ordinary
unfenced block comment. In the pinned
[lexer cursor](https://github.com/momota1029/yulang/blob/5000431825d0f1bb0aac32d4f765054f8a57eaa2/crates/yu-syntax/src/lexical/lexer.rs#L702-L725)
and
[trivia suffix](https://github.com/momota1029/yulang/blob/5000431825d0f1bb0aac32d4f765054f8a57eaa2/crates/yu-syntax/src/lexical/trivia.rs#L344-L370)
the cursor starts at nesting depth 1 after one opener, adjusts depth for
the two ASCII marker pairs, consumes one Unicode scalar otherwise and
leaves the rest beginning just after the first depth-zero close. EOF
with positive depth still consumes the comment trivia; it is not an
actual close. Do not infer a Rust lexer error solely from that outcome.

The pinned-source operation check and manual transcription establish the
exact model used here. The Lean agreement lemma quantifies over all
character inputs, fuel and open depth. Fuel at least the number of
remaining scalars cannot stop it early. At EOF the C661 prefix scanner
remains inside a block with the same older delimiter stack; on a close,
it switches back to code at exactly the remaining suffix. The concrete
nested and multibyte examples instantiate both outcomes. Normal files
within the Rust cursor size bound avoid integer overflow; the Lean
model uses unbounded natural depths, not an overflow/error theorem.

This is a fragment-level source correspondence, not a run of Rust,
not a translation of fenced trivia, arbitrary prefix parsing or the
full structural-recovery walk. The exact real CST is still requested
separately (especially for the split-owner and active-table controls).
