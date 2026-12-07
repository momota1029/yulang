# C685 plan: marked arrow for the correlated rank transfer

The old shared-tag witness is false for `x | (x -> y)`. Use a different single assignment
`X_i = tag_i & (tag_i -> top)`, with empty input row and full output row in the inner arrow.
No authored occurrence is split: X_i remains the value of x in both positions. An environment
whose tested name denotes observed X_i witnesses the required left and right arrow argument
tests. For each finite target Q choose i fresh for its syntax, extract an actual arrow branch,
and use that its domains also omit i.

Target auxiliary: on a type not mentioning i, a successful root variant-i test forces all probes.
Then swap i with j fresh for the finite target domain and relevant environment data. For a variant
probe or a role probe, this hides the extra marker. For an argument probe, the renamed input lacks
i, so passing the marker domain forces it to satisfy the bottom domain. The other observations
are unchanged. Conclude that if observed X_i compares to any freshly supported domain, so does the
weak arrow from phase 1. This would yield transfer for every rank, not just rank one.

Separately, `RowTerm` in the existing source language has variables, empty and join only. A
`rowAll` semantic endpoint cannot simply be written back as a closed syntax term. Do not add a
new constructor or language rule; keep readback/compiler claims separate from the semantic lemma.
