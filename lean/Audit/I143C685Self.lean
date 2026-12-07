import Yulang.I143SelfResume685
import Audit.I143C685Used

namespace Yulang.I143.C685.SelfAudit
open C682 C683 C684 LayoutAudit LatticeAudit
open C680.FreeAxisFamily (ar)
open ActualAudit (strongDependent)
open Yulang.I142.C677 (Declarative)

def flipArg : Actual.Response := ar (.inter (ar a a) a) b
def together : Actual.Response := .pair strongDependent flipArg
def nested : Actual.Response := .variant 85 (.pair b flipArg)
def other : Actual.Response := ar (.inter b (ar b b)) a
def doubleLeft : Actual.Response := ar (.inter a (ar a a)) strongDependent
def different : Actual.Response := ar (.inter a (ar b a)) b
def recovered : List Actual.Response := [strongDependent,flipArg,together,nested,other,doubleLeft]
def pending : List Actual.Response :=
  [different,DirectionalAudit.conflicted,UsedAudit.badJoined,OpenAudit.observed]

#guard recovered.all (fun p =>
  let i := actual p
  (UsedFallbackResume.run i).residual.isSome &&
  SelfResume.check i && (SelfResume.run i).alternatives.length == 1 &&
  !(SelfResume.run i).residual.isSome)
#guard pending.all (fun p =>
  let i := actual p
  (SelfResume.run i).residual.isSome && (SelfResume.run i).alternatives.isEmpty)
#guard (ActualAudit.recovered ++ UsedAudit.positives).all (fun p =>
  let i := actual p
  (SelfResume.run i).alternatives.length == 1 && !(SelfResume.check i))

theorem typed (p : Actual.Response) : Declarative (actual p) (.top,Common.rowEmpty) :=
  declarative_top p

end Yulang.I143.C685.SelfAudit

open Yulang.I143.C685
#print axioms SelfResult.renamed_result
#print axioms SelfResult.clear
#print axioms SelfResult.forget
#print axioms SelfResult.bracket
#print axioms SelfResult.marked_value
#print axioms SelfResult.choose_transfer
#print axioms SelfResult.select
#print axioms SelfPiece.Shape.strong
#print axioms SelfPiece.Shape.upper
#print axioms SelfResume.readback
#print axioms SelfAudit.typed
