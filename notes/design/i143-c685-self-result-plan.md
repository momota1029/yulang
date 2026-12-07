# C685: the result may also reuse the marked slot in a meet

For `x & (x -> x)`, use the same tagged value at all three occurrences in
one witness. Unlike the independent-result proof, the result also contains
the marker. For result observations, swap the marker away from the nested
variant label or role list at the *result* probe, then the target can only
demand the trivial probe of that bare variant. The erased result is top.
Argument probes still use the fresh-tag/bottom argument proof; static rows
are unchanged. At depth zero both arrow children already observe bottom.

This would prove the existing-syntax upper candidate `bottom -> top` with
one common branch, including the actual previously deferred same-slot-result
contrast, without introducing a row constructor or treating as independent
anything that refers to x. The direct correlated union remains separate.
