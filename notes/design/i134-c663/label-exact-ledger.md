# Exact source labels in the selected one-field regular-value model

The existing label key computes an unbounded Nat by folding base 257
with digits 1 through 256 of exact UTF-8. It is not a coincidental
small hash on the current fixtures. The last byte is recoverable by
reducing mod 257; zero occurs only for the empty byte list. Cancelling
the last byte recursively proves that equal keys imply equal byte lists
and equal original Strings. The theorem covers arbitrary strings, not
only named fields in the current grammar. It makes no language-wide
assertion about Unicode normalization or about where a spelling is legal.

Within the already elaborated one-field record graph, equality of the
regular values is exactly equality of the outer spelling and the
recursive field key. For two independently authored preludes the
second condition is exactly equality of the written recursive field,
not equality of the physical occurrence id from the earlier C663
pair. Distinct outer labels cannot be equivalent even at finite
depth zero. This is local structural evidence, not a new global
unfolding-equivalence or stable alpha-renaming theorem and not the
I-134 final target.
