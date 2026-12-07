import Yulang.I143EnvelopeReindex682
import Audit.I143C682Closed

namespace Yulang.I143.C682.ReindexAudit

open Common (Ty Subtype)
open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Declarative)

theorem other_same_value (out : Computation) :
    Declarative NestedAudit.dayBoundary out ↔
      ∀ x : Ty, Subtype (ModularAudit.returned.value (fun _ => x)) out.1 :=
  (Actual.family 31 NestedAudit.defaultResponse out).trans (ModularAudit.returned.upper_diagonal out.1)

theorem closed_same_value (out : Computation) :
    Declarative DefaultAudit.nextBoundary out ↔
      ∀ x : Ty, Subtype (ClosedAudit.returned.value (fun _ => x)) out.1 :=
  (Actual.family 31 DefaultAudit.exactEmptyResponse out).trans (ClosedAudit.returned.upper_diagonal out.1)

end Yulang.I143.C682.ReindexAudit

#print axioms Yulang.I143.C682.ModularEnvelope.Envelope.reindex
#print axioms Yulang.I143.C682.ModularEnvelope.Envelope.upper_reindex
#print axioms Yulang.I143.C682.ModularEnvelope.Envelope.lower_reindex
#print axioms Yulang.I143.C682.ModularEnvelope.Envelope.upper_diagonal
#print axioms Yulang.I143.C682.ModularEnvelope.Envelope.lower_diagonal
#print axioms Yulang.I143.C682.ReindexAudit.other_same_value
#print axioms Yulang.I143.C682.ReindexAudit.closed_same_value
