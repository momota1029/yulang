import Yulang.I143UniformEnvelope682
import Audit.I143C682Closed

namespace Yulang.I143.C682.UniformAudit

open Common (Ty Subtype)
open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Declarative)
open C681.AdaptiveTags (next)
open C681.StableTagSupport (supported)
open C679.NoFiniteProbes (tagged)

theorem other_one (out : Computation) :
    ∃ S : List Nat, supported out.1 S ∧
      (Declarative NestedAudit.dayBoundary out ↔
        Subtype (ModularAudit.returned.value (fun _ => tagged (next S))) out.1) := by
  obtain ⟨S,all,cert,_⟩ := UniformEnvelope.both ModularAudit.returned out.1
  exact ⟨S,all,(Actual.family 31 NestedAudit.defaultResponse out).trans cert⟩

theorem closed_one (out : Computation) :
    ∃ S : List Nat, supported out.1 S ∧
      (Declarative DefaultAudit.nextBoundary out ↔
        Subtype (ClosedAudit.returned.value (fun _ => tagged (next S))) out.1) := by
  obtain ⟨S,all,cert,_⟩ := UniformEnvelope.both ClosedAudit.returned out.1
  exact ⟨S,all,(Actual.family 31 DefaultAudit.exactEmptyResponse out).trans cert⟩

end Yulang.I143.C682.UniformAudit

#print axioms Yulang.I143.C682.UniformEnvelope.upper_by_one
#print axioms Yulang.I143.C682.UniformEnvelope.lower_by_one
#print axioms Yulang.I143.C682.UniformEnvelope.both
#print axioms Yulang.I143.C682.UniformAudit.other_one
#print axioms Yulang.I143.C682.UniformAudit.closed_one
