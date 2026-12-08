# Outward reference to a retained, unclipped port

A call from a retained local lambda back to the enclosing callable can
pass the local lambda's input (and immediate row) in the outward ledger.
The prior check rejects every such mention of the local port. A smaller
safe target exercises exactly the case where this local port has no
owned call clauses: its visible domain is its original raw seed. The
outward demand and the reified arrow must use the very same valuation of
that seed, not duplicate it or eliminate it. Existing rejection of
self-dependence of the enclosing callable is unchanged. In particular this
case cannot justify unclipping a local port with owned calls where its
actual domain is narrowed by those clauses.
