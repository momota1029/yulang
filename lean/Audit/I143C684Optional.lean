import Yulang.I143OptionalResume684
import Audit.I143C684Split

namespace Yulang.I143.C684.OptionalAudit
open C682 C683 LayoutAudit LatticeAudit RepairAudit

def reverse : Actual.Response :=
  .recordDefault 9 (.union .exactEmpty (.record 1 a .exactEmpty)) b
def disjoint : Actual.Response :=
  .recordDefault 9 (.union (.record 2 b .exactEmpty) (.record 1 a .exactEmpty)) b
def nested : Actual.Response := .recordDefault 1 closedUnaffected b

#guard [closedUnaffected,reverse,disjoint,nested].all (fun p =>
  let i := actual p
  (SplitResume.run i).residual.isSome && OptionalResume.check i &&
  (OptionalResume.run i).alternatives.length == 1 &&
    !(OptionalResume.run i).residual.isSome)

#guard (OptionalResume.run (actual mixedFrames)).residual.isSome
#guard (OptionalResume.run (actual mixedFrames)).alternatives.isEmpty

def recognized := OptionalParser.scan closedUnaffected
theorem recognized_true : recognized.isSome = true := by cbv
def layout := (recognized.get recognized_true).val.normal

theorem optional_only_preserved : layout.mandatory = [9] ∧ layout.constrained = [9,1] :=
  ⟨rfl,rfl⟩

def recognized_nested := OptionalParser.scan nested
theorem recognized_nested_true : recognized_nested.isSome = true := by cbv
def layout_nested := (recognized_nested.get recognized_nested_true).val.normal

theorem nested_both_payloads (v : Fin 2 → Common.Ty) :
    ((layout_nested.cells 1).den Empty.elim).value v = .union (v 0) (v 1) := rfl

end Yulang.I143.C684.OptionalAudit

#print axioms Yulang.I143.C684.OptionalOnly.field_mask
#print axioms Yulang.I143.C684.OptionalOnly.optional_mask
#print axioms Yulang.I143.C684.OptionalOnly.envelope
#print axioms Yulang.I143.C684.ClosedUnion.concrete_exact
#print axioms Yulang.I143.C684.OptionalDefault.concrete_exact
#print axioms Yulang.I143.C684.OptionalPush.concrete_exact
#print axioms Yulang.I143.C684.OptionalPiece.make_view
#print axioms Yulang.I143.C684.OptionalPiece.fill
#print axioms Yulang.I143.C684.OptionalAudit.optional_only_preserved
#print axioms Yulang.I143.C684.OptionalAudit.nested_both_payloads
