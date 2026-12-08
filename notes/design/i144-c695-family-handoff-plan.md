# I-144 C695 supplemental fixed scope: actual family handoff

Reuse the already verified C693 GenericFamily compiler and the already
published C695 Receipt type for all ground/family programs. No new AST
recognizer or language semantics. No change to C690, C693, C695's fixed
ground entry, old family prototype, or their counterexamples.

FamilyHandoff.start is the actual C690 EntryPoint.begin on a family
program (not C690's final outcome). Its resume keeps any input that was
already returned or rejected. On a real deferral, test the independent F;
in F try the existing GenericFamily compiler and store the very same
residual in a C695 Receipt. Out of F keep the original residual.

Fixed propositions to check in this addendum:
- For every scope, declaration count, and named family input in unchanged
  F, the actual handoff returns one scheme, and for every symbolic
  valuation and result computation the scheme's upward closure is
  equivalent to independent Typed.
- Every returned receipt originates in the actual initial legacy outcome;
  its exact guarantee quantifies over every valuation/result. No solver
  outcome, guessed witness, or runtime certificate is an input premise.
- All actual refusals are sound without the F premise. The separately
  compiled bridge need not reject all untypable input.
- A separate joined observation (not an edit to the C695 frozen ground
  view) exhibits the above family case and already proved conditional
  ground case. Its rejection soundness has no F premise. It does not
  assert full F on ground or promote evidence attached to a pending
  shadow. No cross-branch type coercion or fall-through.
