# Lexical closure assembly for retained call-site constraints

This is an internal preorder extension to the ground builder. Use a
constructor-directed interpreter with a lexical closure, not an AST
fixture recognizer. Each application of an abstract enclosing argument
generates a fresh result computation, along with its demanded arrow
domain. A captured closure retains the original argument slot; using a
local lambda twice reopens its internal body at two fresh allocations.
Upon reifying a returned lambda, give its own domain a fresh independent
port. Discharge the root demands by intersecting the actual required
arrows and sharing the original argument's immediate row. Do not replace
the shared capture with site-local copies.

This interpreter is bounded internally by a function of source size to
leave arbitrary untyped terms and unsupported cases deferred. Its bound
is not an input and is not used to claim fragment-wide completeness.
No new exterior entry or rejection decision is introduced. At this stage
correctness is to be compared on the actual both program against the
independently established arbitrary result-set solution. General higher
order soundness and a fragment-wide termination/coverage proof remain open.
