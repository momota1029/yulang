import Yulang.I143SpineResume683
import Audit.I143C682Default

namespace Yulang.I143.C683.SpineAudit

open Yulang.I143.C682
open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Input Declarative)
open Yulang.Core.PresenceGeneration (Comp)
open C680.FreeAxisFamily (unitTy row)

private abbrev zero := Common.rowEmpty
private def pureRow : Yulang.Core.PresenceGeneration.RowTerm Empty := .empty

def a : SpinePiece.Piece 2 Empty := SpinePiece.reuse (.basic (.hole 0))
def b : SpinePiece.Piece 2 Empty := SpinePiece.reuse (.basic (.hole 1))
def openTwo : SpinePiece.Spine 2 Empty := .link 1 a (.last 2 b)
def openShadow : SpinePiece.Spine 2 Empty := .link 8 a (.link 8 b (.last 2 (SpinePiece.fn a b pureRow pureRow)))
def missingPayload := SpinePiece.missing 8 openTwo (by decide) a.term
def presentPayload := SpinePiece.present 8 openShadow (by decide) b.term

def head : SpinePiece.Piece 2 Empty := SpinePiece.fn (SpinePiece.fn a a pureRow pureRow) a pureRow pureRow
def actual (p : SpinePiece.Piece 2 Empty) : Input 1 :=
  Actual.input 31 (SpinePiece.fn head p pureRow pureRow).term

def returned (p : SpinePiece.Piece 2 Empty) : ModularEnvelope.Envelope (Fin 2) :=
  ((SpinePiece.fn head p pureRow pureRow).den Empty.elim).fn (ModularEnvelope.template (.fixed unitTy)) zero (row 31)

def expected (p : SpinePiece.Piece 2 Empty) : Computation := ((returned p).upper,zero)

theorem exact_least (p : SpinePiece.Piece 2 Empty) (out : Computation) :
    Declarative (actual p) out ↔ Comp.le Common.model (expected p) out := by
  unfold actual
  refine (Actual.family 31 _ out).trans ?_
  have all (ls : Fin 2 → Common.Ty) : Actual.continuation 31 (SpinePiece.fn head p pureRow pureRow).term ls =
      (returned p).value ls := by
    have h := (SpinePiece.fn head p pureRow pureRow).interp Empty.elim ls
    change Common.arrow _ _ _ _ = Common.arrow _ _ _ _
    exact congrArg (fun ty => Common.arrow ty zero unitTy (row 31)) h
  simp only [all]
  exact ((returned p).isLeastUpper _).trans ⟨fun h => ⟨h,Common.rowEmpty_le _⟩,fun h => h.1⟩

theorem first_label (ls : Fin 2 → Common.Ty) :
    RawFlat.lookup .top (FlatEnvelope.payload (openShadow.fields Empty.elim) ls) 8 = ls 0 := rfl

#guard (ClosedResume.resume (actual missingPayload)).residual.isSome
#guard (ClosedResume.resume (actual presentPayload)).residual.isSome
#guard SpineResume.check (actual missingPayload)
#guard SpineResume.check (actual presentPayload)
#guard (SpineResume.resume (actual missingPayload)).alternatives.length == 1
#guard (SpineResume.resume (actual presentPayload)).alternatives.length == 1

end Yulang.I143.C683.SpineAudit

#print axioms Yulang.I143.C683.RawFlat.field
#print axioms Yulang.I143.C683.RawFlat.optional
#print axioms Yulang.I143.C683.RawFlat.concrete_view
#print axioms Yulang.I143.C683.OpenWidthDefault.raw_present
#print axioms Yulang.I143.C683.OpenWidthDefault.raw_absent
#print axioms Yulang.I143.C683.FlatEnvelope.transport
#print axioms Yulang.I143.C683.FlatEnvelope.defaultPresent
#print axioms Yulang.I143.C683.FlatEnvelope.defaultMissing
#print axioms Yulang.I143.C683.SpinePiece.Spine.interp
#print axioms Yulang.I143.C683.SpinePiece.Spine.low
#print axioms Yulang.I143.C683.SpinePiece.Spine.hi
#print axioms Yulang.I143.C683.SpineRewrite.detect_exact
#print axioms Yulang.I143.C683.SpineRewrite.pass_exact
#print axioms Yulang.I143.C683.SpineResume.sound
#print axioms Yulang.I143.C683.SpineResume.pending_exact
#print axioms Yulang.I143.C683.SpineResume.readback
#print axioms Yulang.I143.C683.SpineResume.rejected_sound
#print axioms Yulang.I143.C683.SpineAudit.exact_least
#print axioms Yulang.I143.C683.SpineAudit.first_label
