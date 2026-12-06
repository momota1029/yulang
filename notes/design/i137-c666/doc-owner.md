# C666: where a selected dash pair is not ordinary comment trivia

At [the pinned expression Item caller](https://github.com/momota1029/yulang/blob/5000431825d0f1bb0aac32d4f765054f8a57eaa2/crates/yu-syntax/src/lexical/expression_item.rs#L104-L165),
the inline declaration-document condition tests Led, the already
inspected declaration line end, and two but not three initial hyphens.
The canonical-line branch tests a distinct Statement permission and
exact measured indentation before consulting the doc judge.
[The low-level Item builder](https://github.com/momota1029/yulang/blob/5000431825d0f1bb0aac32d4f765054f8a57eaa2/crates/yu-syntax/src/lexical/current_item.rs#L162-L179)
disallows ordinary dash trivia when that predicate marks this input.
The Lean classifier proves these two alternatives independently and
does not infer the supplied context or run the outer fence scanner.

[The document judge](https://github.com/momota1029/yulang/blob/5000431825d0f1bb0aac32d4f765054f8a57eaa2/crates/yu-syntax/src/yumark/judge.rs#L131-L204)
counts the maximal hyphen run. An already owned hyphen prefix changes
the number of still unowned marker bytes, not the full marker range.
For a run of three or more, failure of the strict canonical block
check never falls back to the two-byte line marker. In particular
the block opener needs exactly three and horizontal trivia followed
by LF or CRLF, not EOF or bare CR. The inline test alone never claims a
triple. Shifting origin and declaration end together preserves the
inline answer; shifting only one can change it at the boundary.

On an accepted line document, the body judge stops at physical LF or
CRLF, leaving the terminator untouched. A bare CR is body text in this
local judge, unlike the ordinary line-comment scanner. UTF-8 widths
are checked for that difference. These are narrowly scoped Lean
models of the pinned source branches with synthetic controls, not
new Rust parse evidence, a grammar change, or the final I-137 relation.
