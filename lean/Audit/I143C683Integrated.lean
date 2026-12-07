import Audit.I143C683Repair

namespace Yulang.I143.C683.Integrated
open Yulang.I142.C677 (Input Declarative)
open Yulang.I141.C675 (Outcome)
open CommonEffectRequestGeneration (Computation)

theorem keeps_answer {s : Nat} (i : Input s) (answers)
    (found : EndpointPipeline.run i = .inferred answers) :
    RepairResume.run i = .inferred answers := by
  unfold RepairResume.run RepairResume.entry EndpointPipeline.extendEntry
    EndpointPipeline.resume
  change (match EndpointPipeline.run i with
  | .deferred f => _
  | o => o) = _
  rw [found]

theorem preserves_all_deferred_models {s : Nat} (i : Input s) (f : C681.EnvelopeResume.F s)
    (pending : RepairResume.run i = .deferred f) (out : Computation) :
    f.Holds (Yulang.Core.PresenceGeneration.extend Empty.elim out) ↔ Declarative i out :=
  RepairResume.entry.pending i f pending out

theorem all_returned_instances_are_sound {s : Nat} (i : Input s) (adm : i.Admissible)
    (a : Yulang.I141.C675.Alternative s) (mem : a ∈ (RepairResume.run i).alternatives)
    (rows : a.RParameters) (values : a.VParameters) :
    Declarative i (a.instantiate rows values) :=
  RepairResume.entry.sound i adm a mem rows values

end Yulang.I143.C683.Integrated

#print axioms Yulang.I143.C683.Integrated.keeps_answer
#print axioms Yulang.I143.C683.Integrated.preserves_all_deferred_models
#print axioms Yulang.I143.C683.Integrated.all_returned_instances_are_sound
