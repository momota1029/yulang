import Yulang.I143HandlerPoleBarrier685

namespace Yulang.I143.C685.Preservation
open C684
open Yulang.I142.C677 (Input Declarative)
open Yulang.I141.C675 (Alternative Outcome)
open C681.EnvelopeResume (F)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (extend)

variable {s : Nat}
/-- A previously settled outcome is preserved literally, including its
alternative list, clause structure and parameters. -/
theorem settled (i : Input s) (prior : ∀ f : F s, DirectionalResume.run i ≠ .deferred f) :
    StructuredResume.run i = DirectionalResume.run i := by
  have hm : MeetResume.run i = DirectionalResume.run i :=
    UpperResume.passthrough DirectionalResume.entry MeetContext.parse i prior
  have hs : StrongResume.run i = DirectionalResume.run i :=
    (UpperResume.passthrough MeetResume.entry Coeffective.upper i
      (fun f => by change MeetResume.run i ≠ .deferred f; rw [hm]; exact prior f)).trans hm
  have hu : UsedFallbackResume.run i = DirectionalResume.run i :=
    (UpperResume.passthrough StrongResume.entry ProbeContext.fallbackUpper i
      (fun f => by change StrongResume.run i ≠ .deferred f; rw [hs]; exact prior f)).trans hs
  have hv : SelfResume.run i = DirectionalResume.run i :=
    (UpperResume.passthrough UsedFallbackResume.entry SelfPiece.upper i
      (fun f => by change UsedFallbackResume.run i ≠ .deferred f; rw [hu]; exact prior f)).trans hu
  exact (UpperResume.passthrough SelfResume.entry StructuredFallback.upper i
    (fun f => by change SelfResume.run i ≠ .deferred f; rw [hv]; exact prior f)).trans hv

theorem earlier_alternatives (i : Input s) (existsOld : (DirectionalResume.run i).alternatives ≠ []) :
    StructuredResume.run i = DirectionalResume.run i := by
  apply settled i
  intro f impossible
  rw [impossible] at existsOld
  exact existsOld rfl

theorem accepted_sound (i : Input s) (ok : i.Admissible)
    (a : Alternative s) (mem : a ∈ (StructuredResume.run i).alternatives)
    (rows : a.RParameters) (values : a.VParameters) :
    Declarative i (a.instantiate rows values) :=
  StructuredResume.entry.sound i ok a mem rows values

theorem pending_same_models (i : Input s) (f : F s)
    (remains : StructuredResume.run i = .deferred f) (out : Computation) :
    f.Holds (extend Empty.elim out) ↔ Declarative i out :=
  StructuredResume.entry.pending i f remains out

theorem rejected_no_model (i : Input s) (rejected : StructuredResume.run i = .rejected) :
    ¬ ∃ out, Declarative i out :=
  StructuredResume.entry.reject i rejected

end Yulang.I143.C685.Preservation
