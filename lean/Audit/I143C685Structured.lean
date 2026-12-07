import Yulang.I143StructuredResume685
import Audit.I143C685Self

namespace Yulang.I143.C685.StructuredAudit
open C682 C683 LayoutAudit C684 MixedAudit
open C680.FreeAxisFamily (ar)
def use (t f : Actual.Response) : Actual.Response :=
  .recordDefault 1 (.union (.required 1 t) closedSide) f

def arrowOne : Actual.Response := use (ar a b) (ar .top .bottom)
def arrowReverse : Actual.Response := use (ar a b) (ar .bottom .top)
def arrowMeet : Actual.Response := use (ar b a) (.inter (ar .top .bottom) (.base .unit))
def pairOne : Actual.Response := use (.pair a b) (.pair (.inter a b) b)
def pairWrong : Actual.Response := use (.pair a b) (.pair b a)
def variantOne : Actual.Response := use (.variant 77 (ar a b)) (.variant 77 (ar .top .bottom))
def variantWrong : Actual.Response := use (.variant 77 (ar a b)) (.variant 78 (ar .top .bottom))
def unionOne : Actual.Response := use (ar a b) (.union (ar .top .bottom) (ar a .bottom))
def boxed : Actual.Response := .variant 87 (use (.pair a b) (.pair (.inter a b) b))

def positives : List Actual.Response := [arrowOne,arrowMeet,pairOne,variantOne,unionOne,boxed]
def negatives : List Actual.Response := [arrowReverse,variantWrong,UsedAudit.badJoined,OpenAudit.observed]
#guard positives.all (fun p =>
  let i := actual p
  (SelfResume.run i).residual.isSome && StructuredResume.check i &&
  (StructuredResume.run i).alternatives.length == 1 &&
  !(StructuredResume.run i).residual.isSome)
#guard negatives.all (fun p =>
  let i := actual p
  (StructuredResume.run i).residual.isSome && (StructuredResume.run i).alternatives.isEmpty)
#guard (pairWrong :: SelfAudit.recovered ++ UsedAudit.positives ++ ActualAudit.recovered).all (fun p =>
  let i := actual p
  (StructuredResume.run i).alternatives.length == 1 && !(StructuredResume.check i))

end Yulang.I143.C685.StructuredAudit

open Yulang.I143.C685
#print axioms FallbackSubtyping.Cert.sound
#print axioms FallbackSubtyping.derive
#print axioms FallbackSubtyping.certify
#print axioms StructuredFallback.fill
#print axioms StructuredFallback.scan
#print axioms StructuredResume.entry
#print axioms StructuredResume.readback
