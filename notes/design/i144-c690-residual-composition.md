# I-144: compositional model-indexed residuals

Keep F and the fixed outer entry unchanged. This is a proposed general
compiler component for the replacement interface, not a new special
entry for a fixture. Its finite syntax retains explicit family centers,
constructor structure, and unresolved calls, all from resolved AST.

Each symbolic node has (i) a predicate of admissible valuations and
(ii) a vector of result data (value type and row), computed with the
same valuation. Product, variant, and a pure Boolean branch compose
their children's models, without solving their obligations separately.
A call whose callee has a verified symbolic arrow keeps a new
contravariant argument test, together with **all** of the argument's
earlier obligations. The plan is emitted before any supplied type
assignment. For every valuation, arbitrary Common rows and every
output computation, the independent typing judgement is equivalent
to the model predicate and subsumption of the resulting minimum.
The proof does not assume check success as membership in F.

For example a product of two applications to one family variable
requires both singleton bounds at the *same* center; the symbolic
result is not two independent choices. With distinct family centres
those bounds are independent. Constraints whose body is outside the
supported constructors have no compiled residual here, so the higher
entry must keep the original source residual. Unchecked residuals
remain internal, not legacy alternatives or public type syntax.
