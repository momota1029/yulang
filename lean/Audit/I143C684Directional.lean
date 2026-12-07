import Yulang.I143DirectionalResume684
import Audit.I143C684Open

namespace Yulang.I143.C684.DirectionalAudit
open C682 C683 LayoutAudit LatticeAudit UniversalAudit
open Yulang.I142.C677 (Declarative)
open C680.FreeAxisFamily (ar)

def conflicted : Actual.Response := .union a (ar a b)
def domainUse : Actual.Response := ar conflicted b
def reversedUse : Actual.Response := ar (.union (ar a b) a) b
def absorbedMeet : Actual.Response := .inter a (ar a b)

#guard [domainUse,reversedUse,absorbedMeet].all (fun p =>
  let i := actual p
  (OpenResume.run i).residual.isSome && DirectionalResume.check i &&
  (DirectionalResume.run i).alternatives.length == 1 &&
    !(DirectionalResume.run i).residual.isSome)

#guard [conflicted,unstable,OpenAudit.observed].all (fun p =>
  (DirectionalResume.run (actual p)).residual.isSome &&
  (DirectionalResume.run (actual p)).alternatives.isEmpty)

theorem remaining_admissible : (actual conflicted).Admissible :=
  ⟨rfl,by simp [actual,Actual.input,conflicted,nest,Actual.decl]⟩
theorem remaining_typed : Declarative (actual conflicted) (.top,Common.rowEmpty) :=
  declarative_top conflicted

end Yulang.I143.C684.DirectionalAudit

#print axioms Yulang.I143.C684.Directional.Selector.achieved
#print axioms Yulang.I143.C684.Directional.arrowLower
#print axioms Yulang.I143.C684.Directional.arrowUpper
#print axioms Yulang.I143.C684.DirectionalPiece.union_attained
#print axioms Yulang.I143.C684.DirectionalPiece.inter_attained
#print axioms Yulang.I143.C684.DirectionalResume.readback
#print axioms Yulang.I143.C684.DirectionalAudit.remaining_typed
