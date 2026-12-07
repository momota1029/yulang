# C685 plan: the exact endpoint need not be a closed solver term

The all-rank transfer is now checked in Lean. The weak inner arrow S uses a full output-effect
row. An ordinary closed `RowTerm Empty` evaluates to empty. It is not enough to spot this
difference syntactically: perhaps a closed union/intersection of other types represents the same
endpoint. Test this exact equivalence at outer rank one.

Let Q be any finite type whose arrow output rows are all empty. A rank-one decision at argument
E=S gives an actual finite branch of Q with rank-zero domains D satisfying E <= D. Such D cannot
have arrow shape, since with all empty output rows an arrow shape entails the output-row-empty
probe and S does not. As S probes no nonarrow shape, each D is left with trivial and role probes.
A role probe of a D without arrow shape must rely on a nonarrow head in some leaf; prove this
over union/intersection and masks. Build a finite intersection of canonical nonarrow producers
from the heads that actually occur in Q; it observes all the needed role probes and has no
arrow shape. This nonarrow argument also passes Q's same branch, but does not pass the exact
endpoint. Conclude non-representability for all such Q, then verify that observed closed
`TyTerm Empty` instances satisfy this condition under the current unchanged model.
