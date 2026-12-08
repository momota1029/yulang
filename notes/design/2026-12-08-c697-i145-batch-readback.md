# Captured both: arbitrary value/row return coverage

The existing C691 alternative is semantic and already principal on the
batch control. The C696 hand-built syntax witness only fixes unit in the
callbacks; it is not a completeness result. Treat a shared captured f as
one computation with its immediate row r. Each lexical use constrains
its same value to an arrow ().→ C_i and observes that application's row
r ∪ row(C_i). Across distinct uses retain the intersection of the arrow
demands rather than prematurely identifying C_i. The argument of each
returned ignored-argument lambda is fresh. Each g thunk comes from the
authored request and contributes its own rigid row, not another use's.

The proof should work for arbitrary list of use sites. Shape-specific
comparisons are regression theorems, not special paths in the solver.
Do not claim automatic emitting of this case unless the actual compiler
emits it and its full model coverage is checked.

The above arbitrary nonempty-batch proof now closes. It covers both
declarative let paths; even the computed path is covered by the saved
poly model rather than being assumed not to occur. One piece of existing
syntax evaluates to the entire model family. The same code's model set
is verified equivalent to the actual old checked return on both, including
its one principal alternative. For empty batches no assertion is made:
the RHS still has to be typable even though it is not used. The specialized
comparison is a benchmark for the general lexical emitter, not a code path
selected by inspecting the shape of the AST. In overloaded captures the
one shared f's type is the intersection of its use demands; its immediate
effect slot is shared, the result/row witnesses and ignored lambda arguments
are live at their separate lexical sites.
