# I-137 C665: selected dash comment body, not an automatic scope widening

The pinned [physical lexer](https://github.com/momota1029/yulang/blob/5000431825d0f1bb0aac32d4f765054f8a57eaa2/crates/yu-syntax/src/lexical/lexer.rs#L682-L705)
calls the same body reader with slash or dash marker. It leaves the first
CR or LF untouched. But [current Item construction](https://github.com/momota1029/yulang/blob/5000431825d0f1bb0aac32d4f765054f8a57eaa2/crates/yu-syntax/src/lexical/current_item.rs#L162-L179)
checks a predicate using already owned leading layout and origin before
calling the dash scanner. The [read-only expression trivia view](https://github.com/momota1029/yulang/blob/5000431825d0f1bb0aac32d4f765054f8a57eaa2/crates/yu-syntax/src/lexical/trivia.rs#L83-L96)
enables dashes for follower evidence; that is not permission to treat
every dash pair in an original file as comment trivia. The pinned
[parser test source](https://github.com/momota1029/yulang/blob/5000431825d0f1bb0aac32d4f765054f8a57eaa2/crates/yu-syntax/src/tests/owner_decisions.rs)
contains the distinction between commented expressions and separate
minus operators; we hash it but do not run its Rust tests here.

For any already selected dash or slash comment body, the local Lean
reader preserves exact source spelling and untouched remainder.
The two comment forms have identical consumed UTF-8 widths and suffix,
but substituting one marker for another changes the original bytes.
For a clean body ending at CR or LF, the exact previous stack resumes
after the first newline transition, using the stricter C664 slash-body
results. Examples include CRLF after Japanese text, EOF and distinct
`- -y` characters. The raw scope guard is unchanged. Comment/doc
ownership, imported operator context, fence choices and actual parser
projection are not inferred from the bytes by this proof.
