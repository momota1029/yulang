# C689: legacy rejection, exact residual and work-only recovery

One actual resolved leaf is sufficient: with a well-kinded declaration
of unit → (bool ∪ int), the Boolean-literal arm k bool is typable by
the independent shallow judgement; its minimum contains the original
request effect. The original Lean frozen executable reports rejected.
The same source AST gets a candidate with unit → bool.

The executable trace for the union has one initially normalized clause;
the flat row precheck yields one row candidate but the packed solver
yields none. The upper child-grammar scan alone passes; the combined
child scan fails, so the existing packed completeness premises cannot
simply be attributed to this clause. The independent typing and raw
formula model are kernel theorems. The closed rejection and trace are
executable guards, not claims of separately kernel-reduced giant
closed equalities.

UnsupportedGrammar is a separate work-only wrapper. It retains the
exact raw formula for a rejected input outside the certified child
grammar. It leaves actual returned alternatives unchanged and proves
both their soundness and the meaning of pending formulas. The
primitive-union resumption branch independently checks all alias and
literal lower bounds, then returns a verified computation for the
canonical input. No legacy Alternative or successful result is
fabricated. Closed finite unions can be compared by membership; general
right-union splitting is demonstrably invalid. Further extension must
address the offending lower type form instead of erasing its union or
declaring the original program untypable.
