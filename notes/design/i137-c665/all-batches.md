# C665: the complete selected frame, not just one run

Given already observed children with positive Error tokens, flattening
the collected batches recovers every exact raw child index and range.
Each batch collapses to one recovery from the same selected frame,
with no loss of width outside the intervening tokens. The original
observer's recovery filter gives the same yes/no answer for all collapsed
batches as for the raw error occurrences, with arbitrary unchanged
records before and after, when the tested byte window has positive width.

The bounded-record model counts groups and raw fragments separately.
If the ungrouped record stream fits, the grouped stream also fits and
the result is the same, including unchanged earlier/later records.
Do not infer the converse capacity guarantee, equality of the record
list, or equality of the eventual diagnostic ordinal. An actual
projection may fail for other reasons not in the count model. No Rust
binary, canonical lowering or final I-137 proposition is established.
