# Equal retained allocation is not equal physical source position

The complement to the retained-enum example is an ordinary, separate
binary role with an unused name. The 46-byte declaration is inserted at
an earlier source block boundary and is recognized as one of the
prelude's documented skipped rows. Both actual .yu bundles are read.
The retained declarations are identical, the graph actual item remains
28, but the direct entry's terminal paired call block moves from
[524,566) to [570,612) and its block ordinal moves 14 to 15. The queried
consumer source ordinal moves 15 to 16. Crossing the old and new
query ordinals across these two original bundles returns no prelude.

The general strict theorem says that for any two independently written
preludes, equal actual numeric graph ids hold exactly when the retained
declaration counts agree. It is the allocator's normalized-row rule,
not a globally identifying hash of the raw file address. The real block
ranges and crossed-ordinal negative control were independently exercised
through the Lean readers; they are not a Rust engine test or a closed
kernel computation of the full bundle. Preserve the explicit raw source
receipt even when two compared allocations coincide.
