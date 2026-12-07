import Yulang.I143DefaultResume682
import Audit.I143C682Modular

namespace Yulang.I143.C682.DefaultAudit

open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Declarative Input)
open Yulang.Core.PresenceGeneration (Comp TyTerm)
open NestedAudit (dayBoundary)
open ModularAudit (expected boundary_exact)
open C680.FreeAxisFamily (ar localTy)

def nest (q : Actual.Response) : Actual.Response :=
  ar (ar (ar (localTy 0) (localTy 0)) (localTy 0)) q

def rawResponse : Actual.Response :=
  nest (.recordDefault 8 (.record 1 (localTy 0) .emptyRecord) (localTy 1))

def exactEmptyResponse : Actual.Response :=
  nest (.recordDefault 8 .exactEmpty (localTy 0))

def sameLabelResponse : Actual.Response :=
  nest (.recordDefault 1 (.required 1 (localTy 0)) (localTy 1))

def rawInput : Input 1 := Actual.input 31 rawResponse
def nextBoundary : Input 1 := Actual.input 31 exactEmptyResponse
def sameInput : Input 1 := Actual.input 31 sameLabelResponse

#guard (NestedResume.resume dayBoundary).residual.isSome
#guard DefaultResume.check dayBoundary
#guard DefaultResume.check rawInput
#guard (DefaultResume.resume dayBoundary).alternatives.length == 1
#guard (DefaultResume.resume rawInput).alternatives.length == 1
#guard !(DefaultResume.resume dayBoundary).residual.isSome
#guard !(DefaultResume.resume rawInput).residual.isSome
#guard (DefaultResume.resume nextBoundary).residual.isSome
#guard (DefaultResume.resume nextBoundary).alternatives.isEmpty
#guard (DefaultResume.resume sameInput).residual.isSome
#guard (DefaultResume.resume sameInput).alternatives.isEmpty
#guard (DefaultResume.resume Actual.actual).alternatives.length == 1

theorem raw_models (out : Computation) : Declarative rawInput out ↔ Declarative dayBoundary out := by
  change Declarative (Actual.input 31 rawResponse) out ↔ Declarative (Actual.input 31 NestedAudit.defaultResponse) out
  rw [Actual.family 31 rawResponse,Actual.family 31 NestedAudit.defaultResponse]
  rfl

theorem exactEmpty_typed : Declarative nextBoundary (.top,Common.rowEmpty) :=
  (Actual.family 31 exactEmptyResponse _).mpr (fun _ => CommonEffectTypeNormalisation.subtype_top _)

theorem raw_typed (out : Computation) : Declarative rawInput out ↔ Comp.le Common.model expected out :=
  (raw_models out).trans (boundary_exact out)

theorem distinct_guard (x y : TyTerm (Empty ⊕ Fin 2)) :
    (DefaultRewrite.Shape.parse (.recordDefault 8 (.required 8 x) y)).isNone = true := by rfl

end Yulang.I143.C682.DefaultAudit

#print axioms Yulang.I143.C682.DefaultRewrite.Shape.encode_exact
#print axioms Yulang.I143.C682.DefaultRewrite.Shape.extreme_exact
#print axioms Yulang.I143.C682.DefaultRewrite.Atom.exact
#print axioms Yulang.I143.C682.DefaultRewrite.detect_exact
#print axioms Yulang.I143.C682.DefaultRewrite.pass_exact
#print axioms Yulang.I143.C682.DefaultResume.sound
#print axioms Yulang.I143.C682.DefaultResume.pending_exact
#print axioms Yulang.I143.C682.DefaultResume.readback
#print axioms Yulang.I143.C682.DefaultResume.rejected_sound
#print axioms Yulang.I143.C682.DefaultAudit.raw_models
#print axioms Yulang.I143.C682.DefaultAudit.exactEmpty_typed
#print axioms Yulang.I143.C682.DefaultAudit.raw_typed
#print axioms Yulang.I143.C682.DefaultAudit.distinct_guard
