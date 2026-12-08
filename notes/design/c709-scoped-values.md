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
