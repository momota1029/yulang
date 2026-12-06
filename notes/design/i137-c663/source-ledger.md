# Scoped source-to-model crosswalk

Verified integration commit: `5000431825d0f1bb0aac32d4f765054f8a57eaa2`.
The companion script checks 17 exact source blobs and ordered anchors.
This is code reading plus Lean, not an executable Rust test.

| Source | Modeled exactly in this slice | Not inferred |
| --- | --- | --- |
| [Ordinary horizontal scan](https://github.com/momota1029/yulang/blob/5000431825d0f1bb0aac32d4f765054f8a57eaa2/crates/yu-syntax/src/lexical/lexer.rs#L653-L679) | Greedy space/tab run; single CR vs CRLF vs LF are not horizontal. | A general whitespace or Unicode normalization policy. |
| [Leading trivia layout](https://github.com/momota1029/yulang/blob/5000431825d0f1bb0aac32d4f765054f8a57eaa2/crates/yu-syntax/src/lexical/item.rs#L195-L216), [raw scanner](https://github.com/momota1029/yulang/blob/5000431825d0f1bb0aac32d4f765054f8a57eaa2/crates/yu-syntax/src/lexical/trivia.rs#L267-L344) | Typed indentation fold vs raw scalar fold for ordinary trivia. | Fenced/Yumark modes; comments only affect real dispatch through the appropriate view. |
| [Early returns and tail dispatch](https://github.com/momota1029/yulang/blob/5000431825d0f1bb0aac32d4f765054f8a57eaa2/crates/yu-syntax/src/expression/operator_chain.rs#L633-L913) | Adjacent LParen vs ML argument under earlier gates, multiline indentation threshold; emit leading before opening MlArgument. | Root stop flags, nesting budget, layout before the tail, whole CST. |
| [Field acquisition](https://github.com/momota1029/yulang/blob/5000431825d0f1bb0aac32d4f765054f8a57eaa2/crates/yu-syntax/src/expression/tails/fixed_access.rs#L104-L229) | Verified surrounding source: field name needs no grammar gap; dot emission starts the FieldTail. | Accepted tokens must have derived their LED context from the parser; exact source shape alone doesn't provide that. |
| [String escape branch](https://github.com/momota1029/yulang/blob/5000431825d0f1bb0aac32d4f765054f8a57eaa2/crates/yu-syntax/src/literal/mod.rs#L603-L651) | If normal and exactly next quote but no following quote, emits Missing and leaves the quote for the close. A paired escaped-quote-plus-close is valid locally. | String entry mode, Unicode escape parsing, interpolation, or a final owner projection from a real binary. |
| [Doc selection](https://github.com/momota1029/yulang/blob/5000431825d0f1bb0aac32d4f765054f8a57eaa2/crates/yu-syntax/src/lexical/expression_item.rs#L110-L155), [spec §1.2](https://github.com/momota1029/yulang/blob/5000431825d0f1bb0aac32d4f765054f8a57eaa2/spec/01-lexical.md#L16-L43) | Demonstrates why context-free unconditional dash-comment treatment cannot be inferred. Refined guard keeps dash in code outside. | No change to actual docs or the language's dash-comment rule. |

C662's pending same-owner parser observation is still needed. In
particular, the Rust walk's recovery own-root ordinal can be missing
for a top-level Missing/Invalid/Error, so incidence in the original
physical window must remain independently checked.
