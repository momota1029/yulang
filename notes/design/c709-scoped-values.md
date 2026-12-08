# I-148: checked templates for value lets with computation
Keep the original frozen judgement and goal. For a lambda-valued let, inline
capture-avoiding, independently lifted copies of the RHS into the original
lexical body. Keep a computed, unused guard that checks the original RHS
even when there are no uses. This is a compiler analysis, not a runtime
evaluation rewrite. The selected binder cannot be confused with its actual
capture, or an intervening binder. Show all positive and negative declarative
judgments iff (original environment, any original type); mono hypotheses
transport forward but backward reconstructs the value-let rule. Run existing
packet generation and witness validation on the normalized form, and return
the actual whole scheme, not its witness. Name a genuine residual rather
than conjecturing any-size finite witness completeness.

## Separate remaining path: cases under capturing lambdas
Start from the fixed case typing rule. For a list with a constructor tag,
use the declared family proven by that tag, not a guessed inferred head.
Every arm is checked, including later defaults and repeated patterns.
Carry a subtype constraint forcing the whole scrutinee producer to the
nominal family. Payload locals are closed declaration types prepended in
written order. Allocate each arm a distinct slot interval, retain their
bounds and undecided input demands, and take their producer union. Prove
original case typing sound, and cover every declared common output by
joining actual lower instances. Keep the finite witness search separate.
