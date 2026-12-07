import Yulang.I143DeepSplit686

/-! No adapter can replace a settled earlier outcome.  This relates the
last scoped adapter to the frozen C685 entry, and gives both directions
of exact instance readback for the actual authored handler skeleton. -/
namespace Yulang.I143.C686.Preservation
open C682
open C685
open C681.EnvelopeResume (F)
open Yulang.I142.C677 (Input Declarative)
open Yulang.I141.C675 (Outcome Alternative)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (extend)

variable {s : Nat}

private theorem rel {old new : Outcome s}
    (prior : ∀ f : F s, old ≠ .deferred f) (h : new = old) : ∀ f : F s, new ≠ .deferred f :=
  fun f why => prior f (h.symm.trans why)

theorem settled685 (i : Input s) (closed : ∀ f : F s, StructuredResume.run i ≠ .deferred f) :
    DeepSplit.run i = StructuredResume.run i := by
  have a := RequiredParser.settled i closed
  have b := (RecursiveRecord.settled i (rel closed a)).trans a
  have c := (JoinParser.settled i (rel closed b)).trans b
  have d := (SplitOpenParser.settled i (rel closed c)).trans c
  have e := (SplitOptionalParser.settled i (rel closed d)).trans d
  exact (DeepSplit.settled i (rel closed e)).trans e

theorem settled684 (i : Input s) (closed : ∀ f : F s, C684.DirectionalResume.run i ≠ .deferred f) :
    DeepSplit.run i = C684.DirectionalResume.run i := by
  have reached := C685.Preservation.settled i closed
  exact (settled685 i (rel closed reached)).trans reached

theorem chosen_sound (i : Input s) (admitted : i.Admissible)
    (a : Alternative s) (member : a ∈ (DeepSplit.run i).alternatives)
    (rr : a.RParameters) (vv : a.VParameters) : Declarative i (a.instantiate rr vv) :=
  DeepSplit.entry.sound i admitted a member rr vv

theorem pending_unchanged (i : Input s) (f : F s) (h : DeepSplit.run i = .deferred f)
    (out : Computation) :
    f.Holds (extend Empty.elim out) ↔ Declarative i out :=
  DeepSplit.entry.pending i f h out

theorem rejected_unchanged (i : Input s) (h : DeepSplit.run i = .rejected) :
    ¬ ∃ out, Declarative i out :=
  DeepSplit.entry.reject i h

theorem handler_weakening (label : Nat) (body : Actual.Response) (first last : Computation)
    (known : Declarative (Actual.input label body) first)
    (conv : Common.CompEquivalent first last) : Declarative (Actual.input label body) last := by
  have checked := (Actual.family label body first).mp known
  exact (Actual.family label body last).mpr (fun locals => Common.subtype_trans (checked locals) conv.1.1)

theorem readback_exact (label : Nat) (body : Actual.Response)
    (admitted : (Actual.input label body).Admissible)
    (checked : DeepSplit.check (Actual.input label body) = true) (out : Computation) :
    Declarative (Actual.input label body) out ↔
      ∃ a ∈ (DeepSplit.run (Actual.input label body)).alternatives,
        ∃ (rows : a.RParameters) (values : a.VParameters),
          Common.CompEquivalent (a.instantiate rows values) out := by
  refine ⟨fun h => DeepSplit.readback _ checked out h,?_⟩
  rintro ⟨a,mem,rows,values,relabel⟩
  exact handler_weakening label body _ _ (chosen_sound _ admitted a mem rows values) relabel

end Yulang.I143.C686.Preservation
