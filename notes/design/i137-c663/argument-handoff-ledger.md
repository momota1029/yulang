# Why the final line break must not be inside the nested argument

The pinned [tail_normalized early
branches](https://github.com/momota1029/yulang/blob/5000431825d0f1bb0aac32d4f765054f8a57eaa2/crates/yu-syntax/src/expression/operator_chain.rs#L633-L704)
hand a nonempty leading-trivia Item back under MlMode::None before
attempting nesting recovery, assignment, operator selection or a new
argument. The MlArgument constructor uses this restricted mode while
building the inner chain, finishes the child, then passes the same
handoff to the enclosing MlMode::All chain.

ArgumentHandoff663 models this exact early decision after acquiring the
Item, including earlier boundary/stop cases. For every payload, when
leading trivia is ordinary and nonempty, the payload and its trivia
come back together, including a final LF. When it is adjacent and no
stop fired, early-return has not established a boundary. This fills
one local justification of the selected emission trace; it is not a
claim that the actual parser ran the nested-argument branch or keeps all
outer trivia outside every enclosing node.
