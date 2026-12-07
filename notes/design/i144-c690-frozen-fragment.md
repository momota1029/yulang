# I-144 C690: independent decidable fragment and checked interface

I-144 became visible during C690. The previous I-143 per-shape recovery
line stops here. In particular the new F never calls infer, candidate
recognition, constraint generation, normalization, or a solver.
The older C689 union-bearing declaration is a resolved Lean fixture;
it is not legal spelling for a type annotation (§4.7b–4.8).

## F (before proof)

Accept name-resolved source only. A binder stack records whether a
binding is an ordinary binding or the continuation introduced by a
shallow handler. A continuation may be applied as the direct callee,
but not returned, stored in products/records/variants, or passed as
an argument. Ordinary variables, values, nonrecursive let, application,
if, pairs/projections and variants are recursively checked (§10.2,
§10.5.1). Bad applications remain in F if their two subterms are in F;
scope membership must not decide typability. Record construction must
be a closed field spine with distinct fields (ordinary required-field
access is recursive; §4.3 and §10.5.1). The first fragment does not
include record spread/default, permission masks as boundary operations,
or arbitrary higher-order escape of an arm continuation. A request or
handler references a declaration position; the binder stack accounts
for its return and operation arms independently (§10.3.1, §10.5.2,
§10.11). Declaration and external value signatures use written
structural types without explicit unions/intersections or presence
constraints (§4.7b–4.8). Immediate effects and arbitrary instantiated
effect rows are not restricted to finite support. Source coverage of
this static F, not solving success, is an open theorem.

For invariant family inputs use the same AST predicate, independent of
C689's recognizer. Resolved declaration identity determines its center
consistently in the declaration table. Model typing is the independent
recursive judgment after interpreting declarations under an arbitrary
valuation; the returned symbolic scheme is interpreted at that same
valuation. The scheme is returned without receiving that valuation.

## Outer output / proof contracts (fixed before proof)
1. Independently check static F. Inputs outside F return the exact source
   residual. A known legacy rejection is never a final rejection alone.
   Inside F, the actual legacy infer is tried, then a general certified
   normalization/packed analysis of its real retained residual. An
   unhandled constraint is residual; an empty result can be called a
   rejection only with an all-results refutation. Standard symbolic
   transport may reuse C689 as an implementation component, not as F.
2. Fixed expected main result: for all admissible scope/count-indexed
   programs in F, all (arbitrary family valuations where relevant)
   and all well-formed semantic output typings, the independent
   judgment holds iff the outer entry returns some real scheme whose
   instantiated computation is below that output. The order is
   Common's value subtyping and row inclusion; mutual inclusion is the
   equality notion. Outer exactness does not assume a success tag.
3. Fixed independent principal scheme result: for every admissible
   program in F with a declarative result (at any valuation if family),
   an actual returned *single* scheme covers the whole judgment by
   instantiation plus subsumption, uniformly in valuation and output.
4. Fixed rejection result: for all admissible programs (without F),
   an actual final rejection implies no declarative result at any
   valuation. Pending semantics characterize all and only the original
   declaration models. A failed finite syntax check is not a rejection.

Current executable observation (at the freeze): a symbolic send is
returned, but both its pairing with itself and an unused-family
literal are accepted by the independent F and still deferred. The
fixed (a) and (b) are **not** claimed for this implementation. Do not
prove coverage by replacing F with the recognized-success set.
The next general rule must compose family syntax; a deferred member
of F is an implementation gap, never evidence of a typing error.
