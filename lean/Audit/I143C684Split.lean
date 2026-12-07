import Yulang.I143SplitResume684
import Audit.I143C683Repair

namespace Yulang.I143.C684.SplitAudit
open C682 C683 LayoutAudit LatticeAudit RepairAudit
open Yulang.I142.C677 (Declarative)
open CommonEffectRequestGeneration (Computation)

def reverse : Actual.Response :=
  .recordDefault 8 (.inter (.record 2 b .exactEmpty) closed) a

def disjoint : Actual.Response :=
  .recordDefault 8 (.inter (.record 2 b .exactEmpty) (.record 1 a .exactEmpty)) a

def outer : Actual.Response := .recordDefault 9 closedMismatch b

#guard (RepairResume.run (actual closedMismatch)).residual.isSome
#guard (RepairResume.run (actual closedMismatch)).alternatives.isEmpty
#guard [closedMismatch,reverse,disjoint,outer].all (fun p =>
  let i := actual p
  SplitResume.check i && (SplitResume.run i).alternatives.length == 1 &&
    !(SplitResume.run i).residual.isSome)

#guard (SplitResume.run (actual closedUnaffected)).residual.isSome

def recognized := SplitParser.scan closedMismatch
theorem recognized_true : recognized.isSome = true := by cbv
def layout := (recognized.get recognized_true).val.normal

theorem required_and_optional : layout.mandatory = [8,1,2,2] ∧ layout.constrained = [8,2] :=
  ⟨rfl,rfl⟩

theorem fallback_present (v : Fin 2 → Common.Ty) :
    ((layout.cells 8).den Empty.elim).value v = v 0 := rfl

theorem unilateral_retained (v : Fin 2 → Common.Ty) :
    ((layout.cells 1).den Empty.elim).value v = v 0 := rfl

end Yulang.I143.C684.SplitAudit

#print axioms Yulang.I143.C684.SplitChannels.field_mask
#print axioms Yulang.I143.C684.SplitChannels.optional_mask
#print axioms Yulang.I143.C684.SplitChannels.target
#print axioms Yulang.I143.C684.SplitChannels.source
#print axioms Yulang.I143.C684.SplitChannels.envelope
#print axioms Yulang.I143.C684.ClosedSplit.concrete_exact
#print axioms Yulang.I143.C684.SplitDefault.concrete_missing
#print axioms Yulang.I143.C684.SplitPiece.make_view
#print axioms Yulang.I143.C684.SplitPiece.missing
#print axioms Yulang.I143.C684.SplitAudit.recognized_true
#print axioms Yulang.I143.C684.SplitAudit.required_and_optional
#print axioms Yulang.I143.C684.SplitAudit.fallback_present
#print axioms Yulang.I143.C684.SplitAudit.unilateral_retained
