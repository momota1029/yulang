import Yulang.I143SpineRewrite683
import Yulang.I143ClosedResume683

/-! Typechecked adapter from a real previous entrance. Verification covers
both substantiated alternatives and every preserved deferred model. -/
namespace Yulang.I143.C683.Pipeline

open C681.EnvelopeResume (F proceed inspect models_of_member step_pending inspect_readback step_rejection)
open Yulang.I143.C682
open Yulang.I143.C680
open Yulang.I142.C677 (Input Declarative)
open Yulang.I141.C675 (Alternative Outcome)
open CommonEffectRequestGeneration (Computation)
open Yulang.Core.PresenceGeneration (extend)

structure Entry where
  base : {s : Nat} → Input s → Outcome s
  sound : ∀ {s} (i : Input s), i.Admissible → ∀ (a : Alternative s),
    a ∈ (base i).alternatives → ∀ (rows : a.RParameters) (values : a.VParameters),
      Declarative i (a.instantiate rows values)
  pending : ∀ {s} (i : Input s) (f : F s), base i = .deferred f → ∀ out : Computation,
    f.Holds (extend Empty.elim out) ↔ Declarative i out
  reject : ∀ {s} (i : Input s), base i = .rejected → ¬ ∃ out, Declarative i out

def closed : Entry where
  base := ClosedResume.resume
  sound := ClosedResume.sound
  pending := ClosedResume.pending_exact
  reject := ClosedResume.rejected_sound

variable {s : Nat}

def incoming (d : SpineRewrite.Decoder) (f : F s) : F s :=
  SpineRewrite.pass d (LatticeExpose.pass f)

theorem exact_models (d : SpineRewrite.Decoder) (f : F s) (e : Option Empty → Computation) :
    (incoming d f).Holds e ↔ f.Holds e :=
  (SpineRewrite.pass_exact d inferInstance _ e).trans (LatticeExpose.pass_exact _ e)

def resume (p : Entry) (d : SpineRewrite.Decoder) (i : Input s) : Outcome s :=
  match p.base i with
  | .deferred f => proceed (incoming d f)
  | o => o

def check (p : Entry) (d : SpineRewrite.Decoder) (i : Input s) : Bool :=
  match p.base i with
  | .deferred f => inspect (incoming d f)
  | _ => false

private theorem base_pending (p : Entry) (d : SpineRewrite.Decoder)
    (i : Input s) (f : F s) (previous : p.base i = .deferred f) (out : Computation) :
    (incoming d f).Holds (extend Empty.elim out) ↔ Declarative i out :=
  (exact_models d f _).trans (p.pending i f previous out)

attribute [local irreducible] incoming

theorem sound (p : Entry) (d : SpineRewrite.Decoder) (i : Input s) (ok : i.Admissible)
    (a : Alternative s) (mem : a ∈ (resume p d i).alternatives) (rows : a.RParameters) (values : a.VParameters) :
    Declarative i (a.instantiate rows values) := by
  unfold resume at mem
  cases previous : p.base i with
  | malformedDeclarations | rejected => simp [previous,Outcome.alternatives] at mem
  | inferred _ => exact p.sound i ok a (by simpa only [previous] using mem) rows values
  | deferred f =>
    exact (base_pending p d i f previous _).mp
      (models_of_member (incoming d f) a (by simpa only [previous] using mem) rows values)

theorem pending_exact (p : Entry) (d : SpineRewrite.Decoder) (i : Input s) (f : F s)
    (pending : resume p d i = .deferred f) (out : Computation) :
    f.Holds (extend Empty.elim out) ↔ Declarative i out := by
  unfold resume at pending
  cases old : p.base i with
  | malformedDeclarations | rejected | inferred _ => simp [old] at pending
  | deferred q =>
    exact (step_pending (incoming d q) f (by simpa only [old] using pending) _).trans
      (base_pending p d i q old out)

theorem readback (p : Entry) (d : SpineRewrite.Decoder) (i : Input s) (valid : check p d i = true)
    (out : Computation) (typed : Declarative i out) :
    ∃ a ∈ (resume p d i).alternatives, ∃ (rows : a.RParameters) (values : a.VParameters),
      Common.CompEquivalent (a.instantiate rows values) out := by
  unfold check at valid
  split at valid
  next f old =>
    rw [resume,old]
    exact inspect_readback (incoming d f) valid out ((base_pending p d i f old out).mpr typed)
  next => contradiction

theorem rejected_sound (p : Entry) (d : SpineRewrite.Decoder) (i : Input s)
    (bad : resume p d i = .rejected) : ¬ ∃ out, Declarative i out := by
  unfold resume at bad
  cases old : p.base i with
  | malformedDeclarations | inferred _ => simp [old] at bad
  | rejected => exact p.reject i old
  | deferred f =>
    rintro ⟨out,typed⟩
    exact step_rejection (incoming d f) (by simpa only [old] using bad) out
      ((base_pending p d i f old out).mpr typed)

def extendEntry (p : Entry) (d : SpineRewrite.Decoder) : Entry where
  base := resume p d
  sound := sound p d
  pending := pending_exact p d
  reject := rejected_sound p d

theorem passthrough (p : Entry) (d : SpineRewrite.Decoder) (i : Input s)
    (fixed : ∀ f, p.base i ≠ .deferred f) :
    resume p d i = p.base i := by
  unfold resume
  split
  · rename_i h
    exact False.elim (fixed _ h)
  · rfl

end Yulang.I143.C683.Pipeline
