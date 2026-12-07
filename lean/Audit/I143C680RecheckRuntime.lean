import Yulang.I143AxisFamily680
import Yulang.I143RecheckReject680

namespace Yulang.I143.C680.RecheckRuntime

open Yulang.I143.C679
open CommonEffectFormula (Formula)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (TyTerm RowTerm)
open Yulang.I142.C677 (Input Declarative infer)
open AnnotatedFamily (ar boolTy)
open LetEta (comp_refl)

def supplied : TyTerm Empty := ar .bottom .top
def data : Input 1 := AxisFamily.input 31 supplied .bottom [71]
def edited : Input 1 := AxisFamily.input 31 supplied (.base .bool) [71]

#guard match infer data with | .rejected => true | _ => false
#guard match AxisResume.resume data with | .rejected => true | _ => false
#guard match infer edited with | .rejected => true | _ => false
#guard !(AxisResume.check data)

theorem positive : Declarative data
    (boolTy,(AnnotatedFamily.seen (s := 1) supplied .bottom [71]).2) :=
  (AxisFamily.family_exact 31 supplied .bottom [71] _).mpr
    ⟨Common.subtype_refl _,Common.subtype_refl _,comp_refl _⟩

theorem changed_untypable (out : Computation) : ¬ Declarative edited out := by
  intro h
  have impossible := ((AxisFamily.family_exact 31 supplied (.base .bool) [71] out).mp h).2.1
  exact CommonRigidHeadInspection.rigid_mismatch rfl rfl
    (by decide) (by decide) (by decide) impossible


def pureData : Input 1 := AxisFamily.input 31 supplied .bottom []

#guard RecheckReject.check data
#guard RecheckReject.check pureData
#guard (RecheckReject.resume data).alternatives.length == 1
#guard !(RecheckReject.resume data).residual.isSome
#guard (RecheckReject.resume edited).alternatives.isEmpty
#guard (RecheckReject.resume edited).residual.isSome
#guard !(RecheckReject.check edited)


end Yulang.I143.C680.RecheckRuntime

#print axioms Yulang.I143.C680.RecheckReject.prepare_exact
#print axioms Yulang.I143.C680.RecheckReject.resume_sound
#print axioms Yulang.I143.C680.RecheckReject.pending_exact
#print axioms Yulang.I143.C680.RecheckReject.check_readback
#print axioms Yulang.I143.C680.RecheckReject.rejected_sound
#print axioms Yulang.I143.C680.RecheckRuntime.positive
#print axioms Yulang.I143.C680.RecheckRuntime.changed_untypable
