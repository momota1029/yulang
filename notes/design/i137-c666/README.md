# C666: already-read Item extents and raw byte recovery

Pinned [Item.extent](https://github.com/momota1029/yulang/blob/5000431825d0f1bb0aac32d4f765054f8a57eaa2/crates/yu-syntax/src/lexical/item.rs#L810-L851)
derives physical offsets from the successor and widths of the *owned*
leading trivia and payload. It does not derive them from untrusted
fragment-carrier coordinates. The Lean model checks the emitted part
count and that the running successor covers the whole physical extent
before using natural-number subtraction. It does not model arbitrary
`usize` overflow or discover the Rust owner.

For any emitted and unread lists, the remaining range starts after
exactly the emitted UTF-8 width and ends at the payload start. Emitting
one more leading part moves only its remaining start by that part's
width. Coherent relocation of an already valid Item moves every range
by the same amount. A raw assembly hypothesis yields the exact input
slices for the remaining bytes and payload; equal widths alone cannot
authenticate a slice or select a parser owner.

An exact C651 archived `reserved-argument.yu` byte contrast uses the
local `else` Item: one leading byte, payload bytes [1192,1196), unchanged
when the trivia is emitted. A synthetic UTF-8 prefix insertion, out-of-
range counts, insufficient successor and equal-width but distinct trivia
are separate controls. No new Rust executable ran. The result is a
calculation for a supplied successful source partition, not a final
I-137 original-file iff.
