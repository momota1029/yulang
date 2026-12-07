import Audit.I143C684Open

namespace Yulang.I143.C684.Preservation
open Yulang.I142.C677 (Input Declarative)
open Yulang.I141.C675 (Outcome Alternative)
open CommonEffectRequestGeneration (Computation)
open Yulang.Core.PresenceGeneration (extend)

theorem keeps_definite {s : Nat} (i : Input s)
    (done : ∀ f, MixedResume.run i ≠ .deferred f) :
    OpenResume.run i = MixedResume.run i := by
  change (match MixedResume.run i with
    | .deferred f => _
    | o => o) = _
  split
  · rename_i f h
    exact False.elim (done f h)
  · rfl

theorem pending_exact {s : Nat} (i : Input s) (f : C681.EnvelopeResume.F s)
    (h : OpenResume.run i = .deferred f) (out : Computation) :
    f.Holds (extend Empty.elim out) ↔ Declarative i out :=
  OpenResume.entry.pending i f h out

theorem all_instances_sound {s : Nat} (i : Input s) (ok : i.Admissible)
    (a : Alternative s) (mem : a ∈ (OpenResume.run i).alternatives)
    (rows : a.RParameters) (values : a.VParameters) :
    Declarative i (a.instantiate rows values) :=
  OpenResume.entry.sound i ok a mem rows values

end Yulang.I143.C684.Preservation

#print axioms Yulang.I143.C684.Preservation.keeps_definite
#print axioms Yulang.I143.C684.Preservation.pending_exact
#print axioms Yulang.I143.C684.Preservation.all_instances_sound
