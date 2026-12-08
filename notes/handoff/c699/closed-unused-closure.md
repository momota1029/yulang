# C699: validate a discarded closed closure without choosing its scheme

When a value is genuinely unobserved, its obligation is existence of
a pure typing, not an externally visible principal type. Use an
independent whole-operand probe at a concrete ordinary Bottom formal.
A successful probe is justified against the source judgment; it may
use Bottom's existing subtyping-to-arrow rule, but it cannot claim a
scheme for the original closure. Failure is not rejection. The empty
capture context in this probe means only closed closures can use it;
other closures keep their previous path.

For any resolved term the lexical dependency proof transports typing
along lookup agreement at exactly the syntactically used positions.
It permits substitution of an irrelevant binding even across nested
polymorphic captures and scoped handlers. A structurally verified
normalization can therefore replace only a provably unused and
independently typable pure closure RHS by an inert literal. The original
and emitted source then have identical declared result sets. The body
and declaration table remain arbitrary, and no fixture answers are input.
