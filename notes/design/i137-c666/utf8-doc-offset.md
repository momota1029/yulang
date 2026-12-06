# C666: exact line-document byte offsets on UTF-8 input

This packet connects the earlier local character split to a raw byte
scan rather than only comparing example widths. In the standard Lean
UTF-8 encoder a byte below 128 can only come from the matching ASCII
character. In particular no multibyte encoding can introduce a spurious
CR or LF. Encoding and splitting at a physical line break commute,
preserving both the body and its unchanged suffix.

The independent byte-index recipe mirrors the pinned [physical newline
offset](https://github.com/momota1029/yulang/blob/5000431825d0f1bb0aac32d4f765054f8a57eaa2/crates/yu-syntax/src/yumark/judge.rs#L394-L410):
find the first LF and take one off only if its preceding byte is CR.
The theorem matches that numeric result to the UTF-8 width from the
previous character split for every Lean string, including no-break
EOF and a CR immediately preceding CRLF. For an already admitted line
marker the computed doc body endpoint is exactly origin + 2 + this
width (or the remaining UTF-8 width at EOF). No full-file lexer owner
is inferred by that arithmetic.

Replay checks the four-byte, three-byte and two-byte Unicode cases,
bare CR, CRLF at offset zero, and two consecutive CRs. Same exact Rust
source hash as the earlier document packet; no fresh Rust executable.
