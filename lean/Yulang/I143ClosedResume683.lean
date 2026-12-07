import Yulang.I143ClosedRewrite683
import Yulang.I143DefaultResume682

/-! Optional next stage on the actual still-deferred result. Prior
successes and rejections keep their meaning. No extra inputs are
added to the existing resolved AST. -/
namespace Yulang.I143.C683.ClosedResume

open C681.EnvelopeResume (F proceed inspect models_of_member step_pending inspect_readback step_rejection)
open Yulang.I143.C682
open Yulang.I143.C680
open Yulang.I142.C677 (Input Declarative)
open Yulang.I141.C675 (Alternative Outcome)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (extend)

variable {s : Nat}

def incoming (f : F s) : F s := ClosedRewrite.pass (LatticeExpose.pass f)

theorem exact_models (f : F s) (e : Option Empty → Computation) : (incoming f).Holds e ↔ f.Holds e :=
  (ClosedRewrite.pass_exact inferInstance _ e).trans (LatticeExpose.pass_exact _ e)

def base (i : Input s) : Outcome s := DefaultResume.resume i

def resume (i : Input s) : Outcome s :=
  match base i with
  | .deferred f => proceed (incoming f)
  | o => o

def check (i : Input s) : Bool :=
  match base i with
  | .deferred f => inspect (incoming f)
  | _ => false

private theorem base_pending (i : Input s) (f : F s) (old : base i = .deferred f) (out : Computation) :
    (incoming f).Holds (extend Empty.elim out) ↔ Declarative i out :=
  (exact_models f _).trans (DefaultResume.pending_exact i f old out)

private theorem base_sound (i : Input s) (ok : i.Admissible) (a : Alternative s)
    (mem : a ∈ (base i).alternatives) (rows : a.RParameters) (values : a.VParameters) :
    Declarative i (a.instantiate rows values) :=
  DefaultResume.sound i ok a mem rows values

private theorem base_rejected (i : Input s) (bad : base i = .rejected) : ¬ ∃ out, Declarative i out :=
  DefaultResume.rejected_sound i bad

attribute [local irreducible] base incoming

theorem sound (i : Input s) (ok : i.Admissible) (a : Alternative s)
    (mem : a ∈ (resume i).alternatives) (rows : a.RParameters) (values : a.VParameters) :
    Declarative i (a.instantiate rows values) := by
  unfold resume at mem
  cases old : base i with
  | malformedDeclarations | rejected => simp [old,Outcome.alternatives] at mem
  | inferred _ => exact base_sound i ok a (by simpa only [old] using mem) rows values
  | deferred f =>
    exact (base_pending i f old _).mp
      (models_of_member (incoming f) a (by simpa only [old] using mem) rows values)

theorem pending_exact (i : Input s) (f : F s) (pending : resume i = .deferred f) (out : Computation) :
    f.Holds (extend Empty.elim out) ↔ Declarative i out := by
  unfold resume at pending
  cases old : base i with
  | malformedDeclarations | rejected | inferred _ => simp [old] at pending
  | deferred q =>
    exact (step_pending (incoming q) f (by simpa only [old] using pending) _).trans
      (base_pending i q old out)

theorem readback (i : Input s) (valid : check i = true) (out : Computation) (typed : Declarative i out) :
    ∃ a ∈ (resume i).alternatives, ∃ (rows : a.RParameters) (values : a.VParameters),
      Common.CompEquivalent (a.instantiate rows values) out := by
  unfold check at valid
  split at valid
  next f old =>
    rw [resume,old]
    exact inspect_readback (incoming f) valid out ((base_pending i f old out).mpr typed)
  next => contradiction

theorem rejected_sound (i : Input s) (bad : resume i = .rejected) : ¬ ∃ out, Declarative i out := by
  unfold resume at bad
  cases old : base i with
  | malformedDeclarations | inferred _ => simp [old] at bad
  | rejected => exact base_rejected i old
  | deferred f =>
    rintro ⟨out,typed⟩
    exact step_rejection (incoming f) (by simpa only [old] using bad) out
      ((base_pending i f old out).mpr typed)

end Yulang.I143.C683.ClosedResume
