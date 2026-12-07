# I-143: remaining obligation after C689

In the minimal union counterexample, declaration 71 has result type
bool ∪ int and an actual operation arm resumes with a Boolean literal.
The independent shallow judgement types that body. In the frozen
execution it is rejected after one normalized clause reaches the
packed solver with a valid row precheck. The audited lower type contains
an arrow whose argument is bool ∪ int; its upper arrow has unresolved
type positions. The existing child grammar does not support all such
lower types. No change to the frozen solver or to the language
specification was made.

The next exact solver obligation is to carry the contravariant demand
D ≤ A ∪ B when the lower arrow has argument A ∪ B, until the demand
can be processed with its dependencies. It must not be decomposed into
D ≤ A or D ≤ B: D = bool ∪ int is a concrete counterexample. A proof
for a closed comparison in the finite primitive-union vocabulary is
available, but it does not delete a comparison that still has an
unknown on one side. Fix a new scoped packed-solver entry only after
stating the admissible constraint forms, keeping both positive and
negative AST controls. Do not weaken or overwrite a frozen theorem.

Until then, the C689 work branch has two separate deliberately scoped
paths. UnsupportedGrammar keeps the exact raw residual if the old
engine rejects outside its certified child grammar. UnionPlanResume
checks actual matched declaration identities and literal bounds for
a supplied finite primitive-union valuation, and returns a
proof-verified result without inventing a frozen Alternative. The
two results are proved equivalent as model sets when both apply.
The normalized least witness is not a substitute for the whole
uninstantiated invariant-family scheme.

A full result for arbitrary resolved syntax, arbitrary ambient typing,
and the Rust compiler/parser interchange remains open. The positive
symbolic send and mixed tree results are new Lean entry points on the
work branch, not changes to the deployed inference engine.
