# C702 — Boolean conditions on actual outbound call results

Resolved-source branch rule (§10.5): guard subtype Bool, both arms with
unchanged lexical bindings, union of the arm value types and all three
effect rows. Reuse the existing independent Typing judgment and C701's
declarative computed-guard model; an expected type or witness is not an input.

Add one branch action to the joint lexical traversal. State is the old
core plus the finite list of values constrained by a branch (key = the
numbered result already present in the outward demand ledger). A
preexisting concrete Bool adds nothing. A local formal, unowned site,
or other unsupported symbolic value leaves the trial without a checked
answer. An attempted eager closure scan may not keep its extra constraints.
At sealing verify every constraint still refers to a live outward
demand, then compose the usual root closure with one uniform
substitution: only values at recorded sites are intersected with Bool;
their effect rows are unchanged, and all other ports are untouched.

For every port valuation and computation code, interpretation of the
substituted code equals interpretation with a valuation narrowed at the
recorded sites. Each narrowed value is below Bool, and each original
valuation satisfying the recorded obligations is mutually included
after narrowing. For each successful branch visit, the returned guard
obligation has the site's original outbound owner. Verify actual AST
readbacks first for the earlier two-call example and independent
multiple guard sites; unsupported cases are not rejections. No final
F-prime or external entry is fixed.
