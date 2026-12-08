# C699: a supplied lambda is not a let-polymorphic binding

The internal higher-order walker currently substitutes a stored
source closure into every use of the argument of a beta redex.
This is not in general valid at the source typing level: a lambda
parameter is monomorphic, even if its runtime argument is a pure value.
The focused contrast is (\f -> (f 1, f true)) (\x -> x), put next to
an ordinary call of the enclosing abstract parameter. The current
candidate's (int,bool) result must be checked against independent
Typing. In the source, identity's one chosen domain contains both
Int and Bool while its one result would have to fit both; this is
impossible when the demanded pair is (Int,Bool).

A conservative repair is to permit beta-inlining of a supplied closure
only at a single use not stored under another lambda or a let RHS.
Ordinary code arguments can still be shared as one monomorphic code, and
ordinary source value-let can still have fresh generalization at each
use. A closure supplied more than once or captured for repeated use must
be reified as one checked monomorphic code or kept pending. Do not
exclude all higher-order source calls, both, or annotated callbacks.
