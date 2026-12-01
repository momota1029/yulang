# C503: one real pair of paths, and the model counterexample

Fixed inputs are the C502 SourceSupply statement and C498 G06Goal. This work
does not edit either. A finite search can decide the source judgment without
deciding whether the judgment refutes a head in an old model. These are
separate propositions.

## Exact finite paired graph

Data: a state is (written expression, physical expression). A structural move
uses the very same projection, field/tag action, or constructor index on
both sides. A physical equation chase changes only the physical side, consumes
no written action, and may revisit states. The graph is trimmed to the product
of the two expression forests; the physical forest also contains the
subexpressions of the actual finite ordinary equation list. Both endpoints and
all reachable successors lie in this forest. Every graph path therefore
recovers two genuine OriginProbe502 derivations and one common written/physical
action list. Conversely, two genuine probes with the same list yield a graph
path. The finite worklist tests actual reachability, not bounded path length and
not a conjunction of two separately reachable paths. Regressions cover a
self-loop, a two-node physical cycle, and a field mismatch even though the two
separately nominated paths both exist.

## Counterexample to the fixed model clause

The single original candidate is the zero-arity declared constructor 9,
with actual native lower/upper origins at slot 0. The argument's three
coordinates are all 0. The old state's ordinary equation at that same center is
the explicit String row. It is genuinely backed as source, not supplied by a
completed event or a hypothetical output. A concrete old Fits model assigns
String to the ordinary variable and the declared constructor to the independent
native syntax slot. Both checks hold on exactly the same original state.

The original declared DeepHead has a finite certified native replay. An
independent KnownClash also holds for the same roster cell and original
argument: the translated written tag is nominal 9, and the source-backed
ordinary center tag is String. Indeed LocalVerdict502 simultaneously accepts
rigidMatch and rigidMismatch. SourceModelSound502.oldClash would refute the
native head in the exhibited old model. The resulting contradiction refutes
the unchanged universal SourceSupply, not the conditional G06Goal and not
the existing old kernel consequences when supplied with their real premises.
The construction is a real FullProblem and ledger of this interface; it
does not show that a production frontend emits this state.

## Repair boundary

A backed row and an address equality cannot prove that a native pattern
observes the same semantic head as the ordinary center. Keep the ordinary
evidence and its structural checker, but do not turn it into a definitive
mismatch on this mixed interface without a checked, independent bridge.
A possible repair is an authored native-to-ordinary semantic witness on the
same occurrence and path, interpreted in every old Fits model. Another is a
separately named ordinary-only clash judgment with independent exclusion of
native readings. Retained FitsFull equalities cannot discharge the old-Fits
obligation. This note does not adopt either change, alter raw K2 priority,
or start G07.
