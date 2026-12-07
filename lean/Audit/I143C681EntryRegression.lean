import Yulang.I143FullySharedResume681
import Yulang.I143AxisFamily680

/-! Execution-only guard matrix for the new combined entrance. The
proof audits cover the relevant successful model sets separately. -/
namespace Yulang.I143.C681.EntryRegression
open Yulang.I143.C680
open Yulang.I142.C677 (Input)
open Core.PresenceGeneration (TyTerm)

private def supplied : TyTerm Empty := AnnotatedFamily.ar .bottom .top
private def annotated : Input 1 := AnnotatedFamily.input 31 supplied .bottom [71]
private def falseRejection : Input 1 := AxisFamily.input 31 supplied .bottom [71]
private def changedUpper : Input 1 := AxisFamily.input 31 supplied (.base .bool) [71]
private def differentAxes : Input 1 := FreeAxisFamily.input 31 1 1
private def replayed : Input 1 := FreeAxisFamily.input 31 0 1
private def fullyShared : Input 1 := FreeAxisFamily.input 31 0 0
private def collision : Input 1 :=
  { fullyShared with declarations := fullyShared.declarations ++ fullyShared.declarations }

#guard [annotated,falseRejection,differentAxes,replayed,fullyShared].all
  (fun i => (FullySharedResume.resume i).alternatives.length == 1 &&
    !(FullySharedResume.resume i).residual.isSome)
#guard match FullySharedResume.resume changedUpper with | .rejected => true | _ => false
#guard match FullySharedResume.resume collision with | .malformedDeclarations => true | _ => false

end Yulang.I143.C681.EntryRegression
