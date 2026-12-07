import Yulang.I143UniversalResume684
import Yulang.I143UpperResume684
import Audit.I143C684Optional

namespace Yulang.I143.C684.UniversalAudit
open C682 C683 LayoutAudit LatticeAudit
open C680.FreeAxisFamily (ar localTy)
open Yulang.I142.C677 (Declarative)

def swapped : Actual.Response := .recordDefault 8 (.union arrowRight closed) a
def packed : Actual.Response := .pair (.variant 19 mixedFrames) a
def rigid : Actual.Response :=
  .recordDefault 8 (.union closed (.record 1 (ar .top (.base .bool)) (.record 2 a .exactEmpty))) b
def unstable : Actual.Response :=
  .recordDefault 8 (.union closed (.record 1 (ar a b) (.record 2 a .exactEmpty))) a

#guard [mixedFrames,swapped,packed,rigid].all (fun p =>
  let i := actual p
  (UniversalResume.run i).residual.isSome && UpperResume.test i &&
  (UpperResume.run i).alternatives.length == 1 &&
    !(UpperResume.run i).residual.isSome)

#guard (UpperResume.run (actual unstable)).residual.isSome
#guard (UpperResume.run (actual unstable)).alternatives.isEmpty

theorem unstable_admissible : (actual unstable).Admissible :=
  ⟨rfl,by simp [actual,Actual.input,unstable,nest,Actual.decl]⟩

theorem unstable_typed : Declarative (actual unstable) (.top,Common.rowEmpty) :=
  declarative_top unstable

def recognized := UniversalParser.scan mixedFrames
theorem recognized_yes : recognized.isSome = true := by cbv
def layout := (recognized.get recognized_yes).val.normal

theorem first_payload (v : Fin 2 → Common.Ty) :
    ((layout.cells 1).den Empty.elim).value v =
      .union (v 0) (Common.arrow (v 1) Common.rowEmpty (v 0) Common.rowEmpty) := rfl

end Yulang.I143.C684.UniversalAudit

#print axioms Yulang.I143.C684.UniversalEnvelope.Bound.lower_exact
#print axioms Yulang.I143.C684.UniversalEnvelope.Bound.upper_exact
#print axioms Yulang.I143.C684.UniversalEnvelope.profile
#print axioms Yulang.I143.C684.UniversalEnvelope.fn
#print axioms Yulang.I143.C684.UniversalPiece.fromExpression
#print axioms Yulang.I143.C684.UniversalProfile.make_view
#print axioms Yulang.I143.C684.UniversalAudit.first_payload
#print axioms Yulang.I143.C684.UniversalAudit.unstable_typed
#print axioms Yulang.I143.C684.UpperContext.arrowUpper
#print axioms Yulang.I143.C684.UpperRewrite.pass_exact
#print axioms Yulang.I143.C684.UpperResume.exact_readback
