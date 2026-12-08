# Candidate internal interface beyond C692 (not a changed fixed entry)

The remaining example is heterogeneous, not another forwarding alias:
`f = \x -> x`; `g = \x -> (f x,x)`. Keep both closures' saved environments;
do not canonicalize g to f. The observed local compiler already produces g's
body code and its pair result. Its actual outer result is still residual.

A local closure packet can store (1) the authored lambda body and saved
lexical environment through a valuation-indexed decoding of earlier compiled
slots; (2) a parameter type determined from syntax, not from a valuation;
(3) a generated constraint and readback indexed by one actual argument; and
(4) equivalence between the independently typed body in that saved
environment and the generated result after subsumption. Erased proof fields
are produced by the structural compiler and are not inputs to inference.
At scheme formation use a bottom argument only to witness existence, retaining
the body's witness; at every call retain that call's separate argument and
body witness. Monomorphic slots decode to a shared computation. A
polymorphic slot selects one saved closure by resolved lexical slot and
applies it with fresh local evidence, never substituting based on the result
shape or on a matching program text.

Use `NestedWitnessLexical.lexical_two_witnesses` for arbitrary syntactically
compiled argument/type subsumption, not just the least-argument case. The
actual work left is composing one or more heterogeneous descriptors in the
symbolic compiler's environment, and then proving the real run branch returns
the generated packet for every supported AST. A list/DAG whose edges point
to previous lexical bindings may make coverage/termination structural
without solver fuel. The existing F and relation remain unchanged; this is an
internal design candidate, not a new definition of the accepted fragment.
