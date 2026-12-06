# I-137 intake (C660): diagnostic occurrence must see source context

I-137 arrived during C660 on
`integration/m1-final` `5000431825d0f1bb0aac32d4f765054f8a57eaa2`.
Read the [independent C651 audit](https://github.com/momota1029/yulang/blob/5000431825d0f1bb0aac32d4f765054f8a57eaa2/notes/design/supervisor-audit-2026-12-06-c651/README.md),
its runtime, directional and parser probes, byte cases, C651 report and
published source. The original frozen theorem and implementation are
unchanged. This note and its small limit theorem are **not a freeze**
or a repaired parser. I-137 precedes any final I-134 freeze.

## Confirmed failure and necessary guard

The supervisor's exact Lean runtime and proof probes were replayed
against the previously verified C651 public objects. The old entry
still grants the expected original diagnostic; the open block comment
and malformed `if else` argument both grant that same packet. Wrong
call ordinals, no call, other file, line comment and extra space give
the older expected rejections. The clean resolved branch and unloaded
replacement controls passed. The current run did not rerun the Rust
parser; parser outcomes are from the pinned supervisor comparison.

The [byte replay and limit theorem](WindowLimit660.lean) use the two
unchanged audit fixtures. Run `lean -j 1 --trust=0 -DwarningAsError=true --run WindowLimit660.lean`
in this directory. The exact fixture comparison is a Lean runtime check;
the general implication from equal windows is kernel checked with no axioms. The baseline window `[1145,1202)` and the commented window
`[1148,1205)` are literally equal. The inserted opener is physically
*before* the selected window. Therefore **any classifier depending
only on those selected bytes** fails to distinguish these audited
cases. That argument does not dispute the old theorem's isolated
canonical-line relation; it locates the missing premise of a real
source occurrence. No claim is made about a classifier that receives
the original prefix, lexical state, or actual parse tree.

| Obligation before fixing the next proposition | Needed independent source witness |
|---|---|
| Entry and authored ordinal | Old pack remains derived from original path/bytes, not caller input. Match the exact half-open window on that same entry. |
| Starting lexer state | A lexical scan from preceding source through the call boundary, with nested block comments and actual string/comment/doc/fence treatment of the supported fragment. An isolated slice or searching for the last `/*` is not sufficient. |
| Whole terminal call and ordinary argument | A complete written call with no recovery at receiver, field tail or argument; reserved-word arrangements such as `if else` are not a pair of ordinary identifiers. Do not require election/dictionary readiness. |
| Spacing | Prefer actual supported parser whitespace if it fits the fragment. The current canonical-space rejection is witnessed and must remain explicitly outside any claim until repaired. |
| Static fault list | Keep exact ordered old result including token windows, isolate old membership-only relation from executable order/multiplicity, and change only its admission by an authored occurrence. |
| Clean resolved route and inert unloaded bytes | Recheck original trace/wire and unchanged diagnostic/clean outcomes for existing unrelated unloaded path replacements. |

Next: choose the minimal correct parser interface for the scope (including
actual lexical fence behavior; not a raw comment-depth heuristic), then
write the independent source relation and its bidirectional account.
The README metadata/link correction is separate. The repaired proposition
has not been fixed and no I-137 count has begun.
