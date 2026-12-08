# Next executable condition: Boolean result slots

`I146ComputedGuardModelC701` and `I146ComputedGuardPlanC701` separate the
remaining boundary into an ordinary source theorem and a successful
checked representation. The resolved control is
`\f -> f (if f () then f else f)`. Its demand stream has two calls:

1. `f ()`, whose result value must be a subtype of Bool, with its
   existing result row left untouched.
2. `f arg`, where `arg` returns the retained root value and its
   immediate row is the union of the root and first-result rows.

The soundness direction is not a test on the raw result's type.
Intersect the first-result value with Bool *at its generated site*.
A valid original result was already a subtype of Bool and is
equivalent to the intersection; a new arbitrary valuation becomes
admissible at that site after the intersection. Preserve the first
result row and every other site. `guard_plan_checked_is_exact_but_not_emitted`
proves comparison with the independent typing judgment for all
environments, and records the actual joint display returning none.

Implementation target: a constructor-owned name/certificate ledger
produced by the branch case and retained until the normal scoped
packaging. When an already-typed guard is Boolean, use the existing
case. When a guard is an actual known generated value site, add the
condition without guessing its value or attributing it to a binder.
At sealing, use one substitution on all demand and output code (both
syntax positions of a computation are retained although only its value
is narrowed). Confirm old prefixes/ownership as in the joint walk,
alternatives which still lack checked conditions remain actual
residuals. Do not pick a prewritten code based on this control's AST.
