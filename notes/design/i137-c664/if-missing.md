# C664: separate the missing condition and missing else body

At pinned integration `5000431825d0f1bb0aac32d4f765054f8a57eaa2`, the
sliced `if_expr.rs` condition enables contextual `else` and `elsif`
stops; the required operand checks these before ordinary NUD entry and
hands the item back unread on the stop. The condition handles its leading
trivia before recovery, and a missing condition suppresses the parent
arm's fallback marker. The selected ordinary inline else body handles
an active close stop separately. These are local branches, not an
assertion of full parser behavior on edits.

The extent equation is `successor - (leading + payload) + emitted`. If
all leading bytes are already emitted and the successor covers the Item,
this equals payload start. A strict partial leading run gives a point
strictly before payload start. In the selected tape `(if else)`, the
first point is at the start of `else`, and the second at the close.
These are zero-width points. A common UTF-8 prefix displacement moves
both; adding a space *after* `else` changes only the second. The raw
original fixture is hashed and checked by byte roundtrip; it yields
[1192,1192] and [1196,1196] in the **model**. The runtime test does not
collect any fresh Rust records or assert that mutated tapes preserve
Rust owner selection.

Replay: `bash replay-if.sh CHECKOUT PINNED_YU_SYNTAX_SRC LEAN_BINARY EMPTY_OUTPUT`.
