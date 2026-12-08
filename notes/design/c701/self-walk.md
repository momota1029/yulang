# C701 design: one call-constraint walk for a retained root

Keep the frozen runner and fixed propositions untouched. In a single constructor
walk, supply an application policy for ordinary code applications; closure
application still follows the lexical environment. At a call of the retained
root, classify the compiled argument as the whole root or root-independent
before allocating a result slot. Do not recognize a particular authored term.
If the argument mentions the root in any other way, do not declare rejection.
For a successful walk, seal the root using C700's original-valuation arrow
conjunction, and substitute the clipped root in both parts of the body code.
Do not recurse to find a fixed point. A narrower domain can still satisfy
each bare demand by the usual contravariance proof.

The independent comparison is declarative Typing, not the success of this
walk. The initial obligation is equality of all declared outcomes with the
actual checked readback of the previously uncovered self-application; C700
proved the corresponding statement only for a manually supplied plan.
Next generalize to a source-defined recursive syntax using a relation on
result arguments and rows independently of allocation. Verify runtime
exactness and declaration-model equality separately. An unsupported
compound root argument remains residual in the prototype. No final F',
exterior or new specification decision is fixed by this experiment.
