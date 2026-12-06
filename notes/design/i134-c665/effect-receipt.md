# I-134 preparation: transport through the existing scoped effect kernel

This packet strictly compiles the **existing**, unmodified
`lean/Yulang/Effects.lean` blob `4267387626b11cbfc096a72ba476c4a819cfb670`.
The new receipt is optional and scoped: encode a supplied source-style
declaring-path and family spelling, its ordered parameter spellings,
and every occurrence's barrier list. The decoder returns exactly the
same family, list of arguments and barriers on a round trip. Malformed
argument labels cannot be silently ignored. This encoding is a
review aid, not a choice of runtime encoding or module resolution policy.

The receipt reflects and preserves the existing `RowSubset` for mapped
occurrences, and commutes with existing `captured`, `residual`,
`protect`, and one-at-a-time `release` with the corresponding
transported permission. Synthetic tests distinguish same spelling in
different declaring paths, same family with distinct parameter spelling,
and barriers repeated twice. After one release a protected occurrence
is still not captured; after two its actual two activations are gone.

These are facts about finite resolved family keys in the existing Lean
kernel. They do not identify a genuine Yulang declaration path from
syntax, check operation-level coverage, infer open rows, derive new
language semantics, or freeze I-134. The preceding actual `E::o()`
fixture is only a read of its written family spelling. The indexed
family names and barriers in this packet are synthetic controls.
