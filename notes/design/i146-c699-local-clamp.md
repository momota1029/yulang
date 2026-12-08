# C699: preserving a local callee also returned as a value

The first closure eliminates the old callee value only when it does not
occur in the result's value-code. Use the same old value when there is
a correlation: for arbitrary fresh seed x, clamp its value to the
intersection of x and all actual demanded arrows, keeping its row.
Substitute that very same clamped computation everywhere the preserved
callee is mentioned in the result, including nested types. This turns
the domain and result into ordinary existing code. It changes neither
the declarative relation nor which names are captured.

The general equivalence is over all ordinary result types/rows. Forward:
choose the old callee as seed; a valid old value lies below every bound,
so its clamped value is mutually included with it. Backward: the clamp
satisfies every bound. Arrow variance and previously proved structural
type compatibility preserve all outputs. Calls whose own payload
depends on the callee (for example a self-call with the same value as
argument) still stay internal. Do not extend to recursive type solving
by assigning a sample value.
