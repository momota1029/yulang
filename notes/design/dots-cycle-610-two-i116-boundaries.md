# C610: two separate checkers for two different I116 predicates

## Mathematical result

The fixed `I116.SurfaceNoFalseRejectionA594I116` is proved in
`GeneralDeclarativeI65I74SurfaceA2S5LegacyBoundary610.lean`.
The witness is `frozenWitnessRunner`. It makes a fresh original Packet
at the actual file occurrence and checks the old predicate exactly.
This is a proof about the fixed specification, not a proposal to write
to those places in the compiler and not a choice to merge it as runtime.

First recompute the honest original zero-/one-write or two-write pair.
The two branches cannot both accept. Compare the report and everything
except the *first component* of each write-place pair with that pair;
ordered written values and all raw addresses and steps remain exact.
The extra check rejects duplicate places, places of the original
receiver/item/recursive return or RHS, and unencodable written values.

The reverse implication is constructive: transport the wire shape and
the ordered outputs from the recomputed pair, then build a fitting
assignment at the requested distinct fresh places. Starting from the real
prepared assignment, overwrite the finitely many literal bindings.
No original reference can change, and each overwrite preserves all
previous constraints on other fresh places. This proves more generally
that every distinct fresh finite list of those bindings fits the
unchanged original raw graph. The forward implication reads the same
ordered evidence and finite tests straight from the frozen conditions.
No output selects a head and no caller Packet, hint or model is trusted.

## Physical boundary

`scoped_canonical_original_file_checker_holds` additionally requires
`OriginalPhysicalWire`. Exact output destinations, including the
ordered child/parent pair, come from the original physical reads.
This accepts at most one report/wire pair per file occurrence.
Untrusted byte input needs no well-formedness assumption: those facts
are conclusions of any successful check. A report cannot replay at a
second original occurrence even if its new wire is supplied.

A direct `azure` call has the real place 24. The fixed legacy predicate
also admits 30 with the same original Packet, report and authored
events. That is a different fitting witness, not another actual source
reservation; the physical checker rejects it. A check that permits one
wire per report cannot implement the weaker pointwise iff. This is
also witnessed at an actual authored literal in Lean. No contradiction
with the proved frozen goal: that existential permits a weaker runner.

## Recommendation (decision deferred)

Leave the existing frozen statement and proof intact. Keep the
physical checker separate. Before adopting a compiler-facing checker,
have the supervisor independently replay both, and decide whether a
future public goal explicitly includes physical write reservations.
A replay change cannot by itself authorize a new runtime meaning.
The trimmed grammar remains unchanged: ordinary named output, direct
no-child branch or one genuine ground child; no default, arbitrary
signed/row, projections, multiple children, or new recursive-demand
semantics. No modifications to spec, Rust or integration.
