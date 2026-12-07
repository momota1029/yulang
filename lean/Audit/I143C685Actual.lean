import Yulang.I143StrongResume685
import Audit.I143C684Directional

namespace Yulang.I143.C685.ActualAudit
open C682 C683 LayoutAudit C684 LatticeAudit DirectionalAudit
open C680.FreeAxisFamily (ar)
open Yulang.I142.C677 (Declarative)

def meet : Actual.Response := .inter a (ar a b)
def meetFlip : Actual.Response := .inter (ar a b) a
def boxed : Actual.Response := .variant 44 meet
def packed : Actual.Response := .pair meet b
def reversePacked : Actual.Response := .pair a (.variant 45 meetFlip)
def rigid : Actual.Response := .variant 46 (.inter a (ar a (.base .bool)))
def duplicate : Actual.Response := .pair (.variant 47 meet) (.variant 48 meet)
def dependentBox : Actual.Response := .variant 49 (.inter a (ar a a))
def strongArg : Actual.Response := ar meet b
def strongReverse : Actual.Response := ar meetFlip b
def strongRigid : Actual.Response := ar (.inter a (ar a (.base .bool))) b
def strongDependent : Actual.Response := ar (.inter a (ar a a)) b
def wrappedUnion : Actual.Response := .variant 50 conflicted

def recovered : List Actual.Response :=
  [boxed,packed,reversePacked,rigid,duplicate,dependentBox,strongArg,strongReverse,strongRigid]
def pending : List Actual.Response := [conflicted,wrappedUnion,strongDependent,OpenAudit.observed]

#guard recovered.all (fun x =>
  let i := actual x
  (DirectionalResume.run i).residual.isSome &&
  (MeetResume.run i).residual.isSome &&
  StrongResume.check i &&
  (StrongResume.run i).alternatives.length == 1 &&
  !(StrongResume.run i).residual.isSome)
#guard pending.all (fun x =>
  let i := actual x
  (StrongResume.run i).residual.isSome && (StrongResume.run i).alternatives.isEmpty)
#guard [meet,meetFlip,domainUse,reversedUse,absorbedMeet].all (fun x =>
  let i := actual x
  (DirectionalResume.run i).alternatives.length == 1 &&
  (StrongResume.run i).alternatives.length == 1 &&
  !(StrongResume.run i).residual.isSome && !(StrongResume.check i))

theorem pending_typed (p : Actual.Response) : Declarative (actual p) (.top,Common.rowEmpty) :=
  declarative_top p

end Yulang.I143.C685.ActualAudit

open Yulang.I143.C685
#print axioms StrongMeet.clear
#print axioms StrongMeet.forget
#print axioms StrongMeet.observed
#print axioms StrongMeet.selector
#print axioms StrongMeet.flipped
#print axioms StrongPiece.piece
#print axioms Coeffective.pair
#print axioms Coeffective.variant
#print axioms StrongResume.entry
#print axioms StrongResume.readback
#print axioms ActualAudit.pending_typed
