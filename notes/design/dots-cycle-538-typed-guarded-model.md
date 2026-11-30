# C538: nonvacuous typed guarded equation semantics on the supplied table

The typed assignment has a value and a row projection at each finite index.
Only the declared projection of a vertex is constrained. Ground values use
the existing carrier order, row vertices equal the concrete empty row, and
nominal equations retain all ordered arguments with a real row injection.
A guarded value reference consumes one observation depth. The existing
finite recursive block supplies a canonical satisfying assignment; induction
on demand depth proves that every solution agrees with it on the constrained
projection. There is no model oracle, and the universal comparison is not
vacuous.

This model is an independent semantics of *the scoped supplied table*, not
the old ordinary raw evaluator or a redesign of it. The existing fitted raw
fixture actually refutes identifying those two interpretations: the old
kernel puts each ordinary nominal operand in the value injection, so no old
fitted model of that row can agree with the typed carrier, which has a row
injection at the original first ordinal. Row inference, arbitrary effects,
non-point bounds and K2 policy remain outside this scope.
