import Yulang.I143LiteralCallReject687
import Audit.I143C687Echo
import Audit.I143C687Spine

namespace Yulang.I143.C687.LiteralAudit
open Yulang.I141.C675 (Outcome)
open C681.EnvelopeResume (F)
open EchoApply

def isRejection {s : Nat} : Outcome s → Bool
  | .rejected => true
  | _ => false

theorem echo_passes_unrelated : LiteralCallReject.check input = false := rfl
theorem real_bad_literal : LiteralCallReject.check missingFunction = true := rfl

theorem rejects_real_pending (f : F 1) (pending : SpineResume.run missingFunction = .deferred f) :
    LiteralCallReject.run missingFunction = .rejected := by
  change LiteralCallReject.resume SpineResume.entry missingFunction = .rejected
  unfold LiteralCallReject.resume
  change SpineResume.entry.base missingFunction = .deferred f at pending
  rw [pending,real_bad_literal]
  rfl

#guard isRejection (LiteralCallReject.run missingFunction)
#guard isRejection (LiteralCallReject.run wrongArgument)
#guard (LiteralCallReject.run input).alternatives.length == 1
#guard (LiteralCallReject.run (C683.LayoutAudit.actual SpineAudit.dependentNegative)).residual.isSome

end Yulang.I143.C687.LiteralAudit

#print axioms Yulang.I143.C687.LiteralCallReject.sound
#print axioms Yulang.I143.C687.LiteralCallReject.check_exact_negative
#print axioms Yulang.I143.C687.LiteralCallReject.deferred_only
#print axioms Yulang.I143.C687.LiteralCallReject.sound_resume
#print axioms Yulang.I143.C687.LiteralCallReject.pending
#print axioms Yulang.I143.C687.LiteralCallReject.rejects
#print axioms Yulang.I143.C687.LiteralAudit.echo_passes_unrelated
#print axioms Yulang.I143.C687.LiteralAudit.real_bad_literal
#print axioms Yulang.I143.C687.LiteralAudit.rejects_real_pending
