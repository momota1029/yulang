# C601: fix S4 for the canonical option-2 ordinary prefix

The domain is the original canonical A2 file and a real call position, exactly
as for S2. The finite recipe table keeps all written self-recursive record
RHSs (not just the active one) and identifies the actual called item from
physical syntax. Both named items and real self-recursive calls are included.
No candidate table, model, root-safety fact, or regular solve is a premise.

For a recursive binder with field label l, use a shared one-state
positive regular expansion R(p) = {l: R(p)} | p. Its parameter p is an
arbitrary regular nominal-carrier type. Return and RHS have their original
distinct slot addresses. The RHS is evaluated from the same return;
the raw RHS→return constraint is not changed into an equality. The actual
item uses that same return when aliased; the receiver uses the item in
the invariant nominal list constructor. Unconstrained variables and row
coordinates are kept from the parameter, not replaced by a fixed default.

The fixed goal separates (i) soundness for every parameter, (ii) joint
instance exactness by retracting every fitting original assignment at
all its physical slots simultaneously, and (iii) one canonical least
positive item, with no least whole receiver asserted. This is a concrete
specialization of the positive regular coalescing construction; audit the
link to the literal §10.21 solver separately rather than assuming the
old structural solver represents all nominal models.

The executable consumes the original bytes and ordinal, rebuilding S2's
ordered prefix and the independent original recursive roster. It cannot
select a role, move a pending output to the input, classify K2 or write
after selection. Keep, inspect, named and a second real recursive binder
are nonvacuity tests. No existing fixed type is changed.
