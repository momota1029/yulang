# C695 design: does a finite list of actual local valuations always suffice?

C694 shows failure of two *particular* endpoints. This follow-up asks whether
some finite set of actual samples can certify every common target of one
well-typed arm. Introduce a separate invariant payload family
E(X) = (wrap₀(X), X → Unit), where wrap₀ is the variant constructor at a fixed
tag. Study T(X) = (E(X) → Unit) → Unit, with pure rows, by the Common producer
observation semantics. The padding puts both observations of X at the same
finite approximation depth. A single sample's relevant comparison should
admit at most one of the infinitely many distinct bare variant tags.
Test the union of the actual sample payload types against an intermediate
variant outside any finite list, using the arrow-argument observation in
two layers; retain the original independent declarative arm judgement.

Do not infer undecidability or reject a source from failure of a sample list.
If the obstruction succeeds, keep the universal obligation explicitly and
scope it to the fixed common-output finite-sample contract, not arbitrary
symbolic certificates.
