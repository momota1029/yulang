import Yulang.I143DefaultResume682
import Yulang.I143AxisFamily680

/-! Generic preservation of past settled outcomes and runtime controls
on seven resolved ASTs. -/
namespace Yulang.I143.C682.Regression

open Yulang.I143.C680
open Yulang.I142.C677 (Input)
open Yulang.I141.C675 (Outcome)
open Yulang.Core.PresenceGeneration (TyTerm)

def settled {s : Nat} : Outcome s → Prop
  | .deferred _ => False
  | _ => True

theorem nested_keeps {s : Nat} (i : Input s) (h : settled (C681.FullySharedResume.resume i)) :
    NestedResume.resume i = C681.FullySharedResume.resume i := by
  unfold NestedResume.resume NestedResume.base
  split <;> rename_i eq <;> simp_all [settled]

theorem default_keeps {s : Nat} (i : Input s) (h : settled (NestedResume.resume i)) :
    DefaultResume.resume i = NestedResume.resume i := by
  unfold DefaultResume.resume DefaultResume.base
  split <;> rename_i eq <;> simp_all [settled]

theorem old_kept {s : Nat} (i : Input s) (h : settled (C681.FullySharedResume.resume i)) :
    DefaultResume.resume i = C681.FullySharedResume.resume i := by
  have same := nested_keeps i h
  exact (default_keeps i (same.symm ▸ h)).trans same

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
  (fun i => (DefaultResume.resume i).alternatives.length == 1 &&
    !(DefaultResume.resume i).residual.isSome)
#guard match DefaultResume.resume changedUpper with | .rejected => true | _ => false
#guard match DefaultResume.resume collision with | .malformedDeclarations => true | _ => false

end Yulang.I143.C682.Regression

#print axioms Yulang.I143.C682.Regression.nested_keeps
#print axioms Yulang.I143.C682.Regression.default_keeps
#print axioms Yulang.I143.C682.Regression.old_kept
