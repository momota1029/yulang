# I-143: the operation-local binder is not a family center

The source example and authority are I-143, spec §10.26.5(3), §10.3.1, and
§6.5, together with the C676 audit question 3. A family declaration identity
is fixed; its unresolved invariant argument has a named center. Operations,
input/output values, and continuation effect occurrences refer to the same
center. Ordinary local quantification inside each operation is different.

## First obstruction to the existing closed entrance

In the existing resolved core, `Declaration Empty` has no ambient symbolic
family parameter, `SemanticSignature.key` is a Nat, and the handler premise
quantifies over every choice for its operation-local `locals`. The captured
lambda argument is fixed before that premise. Keep the resolved `send` body,
numeric key, input `()`, and arm `k x` unchanged. Change only the
declaration output from a ground family argument to one operation-local type
variable. The arm must then work at the choice bottom. Inverting application
and the captured monomorphic binding gives (X ≤ (bottom,empty)).
Conversely, that inequality suffices for all operation-local choices. The
least body result has value bottom and the original latent key occurrence;
the least lambda therefore has domain bottom, result bottom, and no
immediate effect. This differs from the same fixed-key body instantiated at
Int, which has domain and result Int. The two least types are incomparable.

This is not an untypability claim about the original language-level
symbolic `send`. It rules out one tempting encoding of a shared center
using the current operation-local binder. A genuine symbolic front door
must retain the center as an ambient parameter through the handler premise
and abstract it only at the outer generalization point.

## Next bridge (proposal, not a new frozen proposition)

1. A resolved source reference must keep the declaration identity and the
   family argument center together at the handled occurrence and each
   request use. The center is a name introduced by source resolution, not
   a ground type, solver candidate, fresh operation-local variable, or
   integer-key approximation.
2. Instantiate an ambient center valuation once. Prove that the value
   type, continuation domain, and effect occurrence all read the same
   entry. Reindexing an auxiliary binder must not shift this center.
3. A numeric fixed-key comparison is valid only after a valuation and a
   faithful per-instance mapping have been established. Distinct centers
   may instantiate to equivalent types; permanent allocation of separate
   numeric heads solely from different center names would not establish
   invariant matching. This note chooses no new collision/selection policy.
4. Then prove actual solver readback and single-scheme principality, with
   scope and constraints declared. The independent typing result alone
   does not establish actual returned alternatives.
