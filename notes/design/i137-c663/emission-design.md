# Local byte emission, separate from syntax recognition

What needs a proof after finding the relevant parser branches isn't
merely that the pointer consumed N source bytes. The range of a retained
child depends on where its owner was opened relative to trivia
emission. A leading gap emitted after opening MlArgument would put
the gap inside that child's range even though the raw total is
unchanged. This is exactly why cannot infer child ranges by counting
source bytes unless the emission order is pinned.

Model one recovery-free event stream from the chosen direct branch:
payload and lead bytes, start node, finish node. The interpreter has
a stack and a monotone byte cursor, separates token emissions from
child nodes, and reports failure on unbalanced finishes or unclosed
frames. An independent arithmetic description derives all three
child ranges from the five original tape segments. Show equality of
the interpretation and this arithmetic result, and that moving the gap
into the argument can preserve total byte count but changes the
retained range. No general Rust recognition, projector or Rowan
dependency semantics are assumed proved.

The ordering is tied to the pinned binding body
[entry emission](https://github.com/momota1029/yulang/blob/5000431825d0f1bb0aac32d4f765054f8a57eaa2/crates/yu-syntax/src/declaration/binding.rs#L455-L519),
[the chain wrapper](https://github.com/momota1029/yulang/blob/5000431825d0f1bb0aac32d4f765054f8a57eaa2/crates/yu-syntax/src/expression/operator_chain.rs#L108-L144),
[the parenthesized start/finish](https://github.com/momota1029/yulang/blob/5000431825d0f1bb0aac32d4f765054f8a57eaa2/crates/yu-syntax/src/expression/delimited.rs#L90-L135),
[fixed field emission](https://github.com/momota1029/yulang/blob/5000431825d0f1bb0aac32d4f765054f8a57eaa2/crates/yu-syntax/src/expression/tails/fixed_access.rs#L119-L150)
and [argument lead-before-open](https://github.com/momota1029/yulang/blob/5000431825d0f1bb0aac32d4f765054f8a57eaa2/crates/yu-syntax/src/expression/operator_chain.rs#L881-L929).

`expected_observation_uses_real_tape663` links the projected trace
to the original guarded prediction: byte segments are not provided by
the observer, and the interpreted child spans must be the exact C662
source windows. The source proof gives the witness tape; the new
numerical interpreter never consults any supplied child range.
Misplacing the lead by moving it into MlArgument preserves every source
byte and the terminal end but provably fails same-owner matching whenever
the lead is nonempty. Recovery projection is still a separate source of
truth. The exact three-node shape and clean root in the Rust parser
remain to be checked; the emission theorem uses a selected projected
trace and does not prove the actual parse chose it.
