# I-144 C692: compile a generalized lambda binding, not a special case for a failing program

The fixed predicates and implementations from C690–691 are unchanged, including
their counterexamples. The next entry may replace an actual pending symbolic
family result with a separately labeled indexed plan. It never treats failure
to compile/validate as a source rejection. F still does not depend on the compiler.

Proposed local contract: for every symbolic table, valuation, mono captured
environment, and applicable source shape, compiling a lambda RHS and its body
with the appropriate lexical binding-kind context produces a principal plan of
the **actual** next entry. A call checks the least computation of that call's
argument and supplies it as a fresh parameter to the lambda body. Captured
computations remain shared, including signed rows. The RHS is not assumed to
have a least type. Computed and generalized source derivations must both be
accounted for; do not optimize away the computed branch before proving inclusion.

Do not redefine family types or change public syntax. Validate the relational
conditions after choosing a valuation and the actual arguments; an untested
condition remains pending. The proposed entry still has the existing Resolved 1
carrier on the family side. Arbitrary operations, whole-F completeness/principal
coverage, and a decision procedure for arbitrary Common semantic arguments are
separate obligations. Controls include the pending polymorphic let from C691,
reordered capture/argument positions, shared rows, an incompatible argument,
and a source shape that the generalized layer still declines.
