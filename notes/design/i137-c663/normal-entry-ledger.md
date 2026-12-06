# Connecting the first quote to the normal-body proof

The pinned normal opener sees a run of quotes: one or two begins a
normal string and consumes one quote, three or more begins a heredoc
and consumes their full run. The next quote in a two-quote run is the
ordinary close, not a special empty-heredoc opener.

NormalEntry663 matches the restricted C661 event classifier to this
first branch for all byte-bearing character lists starting with a quote.
It then composes the scoped quoted-body proof at the original cursor:
if the traversal leaves normal literal mode, its first close comes from a
valid ordinary body and resumes on exactly the same suffix and stack.
This uses the selected unfenced, same-line fragment. Heredocs, line
continuations, interpolation and the full original parser context are
not inferred. The same [pinned literal source](https://github.com/momota1029/yulang/blob/5000431825d0f1bb0aac32d4f765054f8a57eaa2/crates/yu-syntax/src/literal/mod.rs#L77-L141)
was among the original C663 exact source hashes.
