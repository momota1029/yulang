# I-144: the fixed total-parameter interface is refuted

The fixed fragment is unchanged. In the frozen interface every returned
scheme has one parameter type Params, independent of the interpretation v
of the unresolved family. Its soundness is universal in v and in p:Params.
This is stronger than Decision 5, and in general impossible.

Use the existing symbolic send with one family variable α. In the
resolved AST form the ordinary application send true. At v(α)=Bool,
the term has a typing and the resumption emits its declared latent
operation effect. At v(α)=Int it has no type: the contravariant input
comparison requires Bool ≤ Int. The test reads no guessed result or
candidate from the source; the AST, declaration and two valuations
have explicit identities. Both independent membership and layout
admissibility are kernel checked.

For an entry exact on F, the first valuation supplies an actually
returned scheme and an inhabitant p of its Params. Applying its
soundness at the second valuation and the same p contradicts the
independent typing proof. A principal scheme's covering property
yields the same contradiction. This proves nonexistence for **any**
entry with the frozen result type, not just the current executable.
It does not disprove the source fragment or I-144's mathematical goal.

Keep the freeze and its counterexamples unchanged. Proposed internal
interface for the next fixed contract: parameters or an explicit
instantiation guard depend on v. The same plan denotes the pending
model set before valuation; a checked instance is available exactly
where the applicability holds. A valuation where no instance exists is
not a rejection of the polymorphic program as a whole. Do not extend
public/display syntax and do not put an unchecked obligation into a
returned legacy Alternative. For a finite primitive-union valuation an
actual Boolean comparison can certify readiness/rejection at that
valuation; the arbitrary-type case remains an explicit residual.
