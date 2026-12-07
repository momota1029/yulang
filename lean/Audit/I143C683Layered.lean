import Yulang.I143LayeredResume683
import Audit.I143C683SpineShape

namespace Yulang.I143.C683.LayeredAudit

open Yulang.I143.C682
open Yulang.I142.C677 (Input Declarative)
open CommonEffectRequestGeneration (Computation)
open Yulang.Core.PresenceGeneration (TyTerm Comp)
open SpineAudit (a b actual expected)
open C680.FreeAxisFamily (ar localTy)

def spine : LayeredOpen.Source 2 Empty := .link 1 a (.last 2 b)
def stacked : LayeredOpen.Source 2 Empty := .put 8 (.put 7 spine a.term) b.term
def payload := stacked.asPiece
def checkInput : Input 1 := actual payload

theorem labels_preserved : stacked.normal.labels = [8,7,1,2] := by decide

#guard (SpineResume.resume checkInput).residual.isSome
#guard LayeredResume.check checkInput
#guard (LayeredResume.resume checkInput).alternatives.length == 1
#guard !(LayeredResume.resume checkInput).residual.isSome

set_option maxHeartbeats 0 in
set_option maxRecDepth 250000 in
set_option cbv.maxSteps 2500000 in
theorem certificate : LayeredResume.check checkInput = true := by cbv

theorem exact_least (out : Computation) :
    Declarative checkInput out ↔ Comp.le Common.model (expected payload) out :=
  SpineAudit.exact_least _ _

theorem readback (out : Computation) (typed : Declarative checkInput out) :
    ∃ a ∈ (LayeredResume.resume checkInput).alternatives,
      ∃ (rows : a.RParameters) (values : a.VParameters),
        Common.CompEquivalent (a.instantiate rows values) out :=
  LayeredResume.readback _ certificate out typed

def closedSource : Actual.Response := .record 1 (localTy 0) (.record 2 (localTy 1) .exactEmpty)
def wrap (a b : Actual.Response) : Actual.Response := ar (ar (ar a a) a) b
def nextResponse : Actual.Response := wrap (localTy 0) (.recordDefault 8 closedSource (localTy 0))
def nextInput : Input 1 := Actual.input 31 nextResponse

theorem next_typed : Declarative nextInput (.top,Common.rowEmpty) :=
  (Actual.family 31 nextResponse _).mpr (fun _ => CommonEffectTypeNormalisation.subtype_top _)

#guard (LayeredResume.resume nextInput).residual.isSome
#guard (LayeredResume.resume nextInput).alternatives.isEmpty

end Yulang.I143.C683.LayeredAudit

#print axioms Yulang.I143.C683.LayeredOpen.Source.exact
#print axioms Yulang.I143.C683.Pipeline.passthrough
#print axioms Yulang.I143.C683.Pipeline.sound
#print axioms Yulang.I143.C683.Pipeline.pending_exact
#print axioms Yulang.I143.C683.Pipeline.readback
#print axioms Yulang.I143.C683.Pipeline.rejected_sound
#print axioms Yulang.I143.C683.LayeredAudit.labels_preserved
#print axioms Yulang.I143.C683.LayeredAudit.certificate
#print axioms Yulang.I143.C683.LayeredAudit.exact_least
#print axioms Yulang.I143.C683.LayeredAudit.readback
#print axioms Yulang.I143.C683.LayeredAudit.next_typed
