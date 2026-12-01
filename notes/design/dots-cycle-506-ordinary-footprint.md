# C506: an explicit capture footprint for the original ordinary G06 wires

On the original translated code and fixed wire, record each actual capture lookup together
with its projection (center, lower, upper). Whole equations use the original logical
substitution, structural checker wires branch on code/wire together, and matched nominal
arguments read in ordinary actual mode. Wire/code mismatches take no capture. The
old frozen predicate also consumes full captures for precisely the old `reads` list.

For every state, capture pair, pattern, argument, and fixed old wire, equality at
the recorded projections implies equality of the old Bool, not just existence of
another wire or denotation equivalence. Names outside a selected native table stay
unchanged. A mixed completeness result, if proved, must retain original authored
origins and sufficient original native replay fuel; it cannot justify rejection from a
failed fallback, add a language rule, repair universal SourceSupply, or start G07.

For overlap: fix one ordinary fallback, and preserve all projections actually consulted
by the fixed old ordinary wire. Pin just the corresponding native lower or upper
name. Always reuse the fallback center, which the native leaves never read.
Per binder per end, either validate the pinned key directly or use the old finite
list of keys. Prove exactness for compatible captures, not joint unrestricted
completeness: an ordinary solution using different observed names may still work.

The sharper next question is exact fuel handling: at each specified old fuel, compare
the old dependent replay projected to the ordered binding list with the same-fuel
structural receipt followed by validation of every old atom. This should preserve
even successful tight fuel below the universal sufficient bound and failing short
fuel. Prove identities for transforming and concatenating the original receipts,
then induct on the unchanged old replay cases, not the language derivation.
