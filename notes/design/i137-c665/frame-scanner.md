# C665: one-frame run scanner, ordered fragments and the cap

The executable model accepts an already selected CST frame's list of raw
Error token ranges and ordinary child separators, assuming every raw
error has a positive-width range. It retains the true element count,
including separators. In the retained last-to-first pending buffer a
child extends the run precisely on physical adjacency. A normal child
(including a zero-width Missing), an actual gap, or EOF flushes the
buffer. This does not compute children from source bytes or visit a
separator's subtree; emissions in other frames are not attributed here.

The proof gives the exact ordered raw fragment/index list upon flattening
and independently proves that every emitted batch consists of positive
contiguous fragments with consecutive raw indices, first address and
last endpoint. Thus C665's full read-only observer result is identical
when comparing one successful merged run or its positive constituents
with the same frame owner, while keeping all other records. A missing
or duplicated anchor remains rejected. An entirely unavailable
projection is always rejected, never treated as an empty list.

The abstraction of Rust's checked record counter starts at or below a
cap. Reserving `n` emitted record slots succeeds iff start + n fits,
returning that exact next ordinal. Coalescing can **change** later
global recovery ordinals and success of this capacity check, even
though geometry agrees on successful observations. At `u32Max−1`,
one reserved record fits and two do not. This is a synthetic counter
contrast, not evidence that a production sized source reaches it.
The raw child index/checked conversion are separate obligations.

The structural walk source, previous exact observer body and fixture
hashes are verified by [the scoped replay](replay-frame.sh). The
observer body is compiled with its unrelated import changed to Std in
the extract. These are Lean models/read-only comparisons, not a new
Rust observation, parser or language design. No final freeze.
