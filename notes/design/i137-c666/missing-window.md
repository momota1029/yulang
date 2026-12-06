# C666: ordinary Item missing points versus separately observed boundaries

In the pinned [required operand emitter](https://github.com/momota1029/yulang/blob/5000431825d0f1bb0aac32d4f765054f8a57eaa2/crates/yu-syntax/src/expression/required_operand.rs#L229-L252),
a pending boundary contributes its independently supplied coordinate.
For an ordinary stop the emitter uses the unread-range start; on the
selected EOF-leading route this happens after EOF-leading emission.
The distinguished cases are inputs to this local model, not emitted
by a newly verified source parser.

Given a successful ordinary Item extent, its selected remaining-start
point lies in its physical extent. The unchanged C662 observer
declarations (compiled with the prior import replaced by Std in the
focused extract) reject that marker under any covering target, even
with unknown direct-root owner. In contrast, shrinking the target to
the payload may hide the earlier leading point. The archived C651
fixture's `else` start makes 1191 versus 1192 a concrete *model*
comparison, not an additional Rust parse observation.

A true boundary coordinate must be relocated explicitly when relocating
an observation; forgetting to move it cannot be fixed by the ordinary
extent equation. Scope and failure conditions remain separate. This
does not assert parser coverage, invalidate the frozen C651 theorem,
or fix I-137 or I-134.
