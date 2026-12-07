# I-143: next exact obligation after C688

The final checked-resume adapter returns one alternative and no residual
for the real `sameTagUnion` and distinct-head `unsupported` controls. For
`sameTagUnion`, the outer selected slot is the same A as the inner
`A → A`. The independent slot B is the *same* B in the union and the
second component of the pair. The original all-fresh test has no valid
lower certificate for the factored payload. The new sample uses a fresh
A and B = bottom at both occurrences; the outer guard still sees that
same fresh A. The syntax gate rejects changed labels, shared A/B, or a
different repeated slot.

Do not infer universal completeness or principality from these guards.
`CheckedMasked.exact` quantifies over admissible inputs satisfying the
new `covered` test. `CheckedMasked.principal_criterion` also requires
that test. Where the checked outcome is a singleton, the same exact
model relation supplies contextual principality, not syntactic uniqueness.

## First remaining bridge: actual, pre-valuation symbolic return

Use the existing resolved `send` receipt and its two source references.
`SymbolicSend.compile` reads the original resolved AST and emits a
family-center-indexed semantic recipe. `SymbolicSendEffect.offer` represents
one center in the accepted value, result and invariant latent family
argument, with no immediate effect. `SymbolicGroundLink.project` is an
explicit valuation-driven translation to the **existing** actual inference
entry. It does not infer the valuation. `ClosedGroundMenu` covers all
four base types for the retained declaration 71. The separate
`GroundProfile` rule checks a finite declaration roster once; the kernel
checks IDs 71 and 72 over all four base values. The actual outcome is
unchanged by reindexing the table. No data-dependent numeric key has
been assigned before a valuation.

The missing theorem has two separate directions: (1) for every externally
well-resolved input in this source fragment, the actual outer infer/resume
returns a symbolic alternative without a supplied valuation; (2) every
independently derived computation is covered by instantiation and
subsumption of that returned scheme, and every such instance is sound.
The source family reference must remain in the returned row. An operation
local freshly bound by the declaration is not the same as the author's
captured invariant family center: the C688 same-AST negative control
forces the old local model to bottom, so existing solver soundness
precludes treating its alternative as the fixed-Int instance.

Begin on a new layer over the current results. Preserve open questions
about general solver policy, I-142 frozen source, old readback, and the
negative nonfunction control. Do not weaken the specification by
assuming a decoded alternative, guessed solved assignment, or prechosen
valuation as input to the general theorem. General unresolved type terms,
complete environment coverage and whole-project verification remain open.

### Minimal next experiment

Keep the new entry separate. On the same checked AST, let the symbolic
result carry the resolved declaration reference and its binder index, not
a key that is already monomorphic. First specify a forgetful comparison
with the existing grounded outcome for every externally supplied base
valuation. Then specify source typing directly for an uninstantiated
result, rather than defining it to be `infer` or `project` membership. Add
a negative test where the handler reference uses a different binder even
if two valuations later make the arguments equal. A real symbolic
read-back must exhibit the single source-derived family scheme in the
returned result before these valuations are supplied.
