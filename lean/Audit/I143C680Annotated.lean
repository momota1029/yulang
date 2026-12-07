import Yulang.I143AnnotatedFamily680
import Yulang.CommonRigidHeadInspection

namespace Yulang.I143.C680.AnnotatedAudit

open AnnotatedFamily
open Yulang.I143.C679
open Yulang.I142.C677 (Input Declarative infer)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp TyTerm)
open Yulang.I143.C679.LetEta (comp_refl)

def suppliedArg : TyTerm Empty := ar .bottom .top
def former : Input 1 := input 31 suppliedArg .bottom []
def carrying : Input 1 := input 31 suppliedArg .bottom [71,31]
def wrongAnnotation : Input 1 := input 31 suppliedArg (.base .bool) []

#guard (infer former).residual.isSome
#guard (Combined.resume former).residual.isSome
#guard (Combined.resume former).alternatives.isEmpty
#guard SymbolicResume.check former
#guard (SymbolicResume.resume former).alternatives.length == 1
#guard !(SymbolicResume.resume former).residual.isSome
#guard SymbolicResume.check carrying
#guard (SymbolicResume.resume carrying).alternatives.length == 1
#guard !(SymbolicResume.resume carrying).residual.isSome
#guard SymbolicResume.check wrongAnnotation
#guard match SymbolicResume.resume wrongAnnotation with
  | .rejected => true
  | _ => false

theorem positive (keys : List Nat) :
    Declarative (input (s := 1) 31 suppliedArg .bottom keys)
      (boolTy,(seen (s := 1) suppliedArg .bottom keys).2) :=
  (family_exact _ _ _ _ _).mpr
    ⟨Common.subtype_refl _,Common.subtype_refl _,comp_refl _⟩

theorem edited_untypable (out : Computation) : ¬ Declarative wrongAnnotation out := by
  intro h
  have impossible := ((family_exact 31 suppliedArg (.base .bool) [] out).mp h).2.1
  exact CommonRigidHeadInspection.rigid_mismatch rfl rfl
    (by decide) (by decide) (by decide) impossible

theorem same_result_with_row (keys : List Nat) (out : Computation) :
    Declarative (input (s := 1) 31 suppliedArg .bottom keys) out ↔
      Comp.le Common.model (boolTy,(seen (s := 1) suppliedArg .bottom keys).2) out :=
  ⟨fun h => ((family_exact _ _ _ _ _).mp h).2.2,
    fun h => (family_exact _ _ _ _ _).mpr ⟨Common.subtype_refl _,Common.subtype_refl _,h⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
set_option cbv.maxSteps 8000000 in
theorem former_check : SymbolicResume.check former = true := by cbv

theorem former_all (out : Computation) (typed : Declarative former out) :
    ∃ a ∈ (SymbolicResume.resume former).alternatives,
      ∃ (rows : a.RParameters) (values : a.VParameters),
        Common.CompEquivalent (a.instantiate rows values) out :=
  SymbolicResume.check_readback former former_check out typed

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
set_option cbv.maxSteps 8000000 in
theorem carrying_check : SymbolicResume.check carrying = true := by cbv

theorem carrying_all (out : Computation) (typed : Declarative carrying out) :
    ∃ a ∈ (SymbolicResume.resume carrying).alternatives,
      ∃ (rows : a.RParameters) (values : a.VParameters),
        Common.CompEquivalent (a.instantiate rows values) out :=
  SymbolicResume.check_readback carrying carrying_check out typed

end Yulang.I143.C680.AnnotatedAudit

#print axioms Yulang.I143.C680.CapturedUpper.extract_exact
#print axioms Yulang.I143.C680.CapturedUpper.factor_exact
#print axioms Yulang.I143.C680.CapturedUpper.compact_exact
#print axioms Yulang.I143.C680.CapturedUpper.linked_exact
#print axioms Yulang.I143.C680.CompareHeads.splitHeads_exact
#print axioms Yulang.I143.C680.CompareHeads.pass_exact
#print axioms Yulang.I143.C680.SymbolicResume.prepare_exact
#print axioms Yulang.I143.C680.SymbolicResume.resume_sound
#print axioms Yulang.I143.C680.SymbolicResume.pending_exact
#print axioms Yulang.I143.C680.SymbolicResume.check_readback
#print axioms Yulang.I143.C680.SymbolicResume.certified_rejection
#print axioms Yulang.I143.C680.AnnotatedFamily.typed_mono_call
#print axioms Yulang.I143.C680.AnnotatedFamily.handler_exact
#print axioms Yulang.I143.C680.AnnotatedFamily.family_exact
#print axioms Yulang.I143.C680.AnnotatedAudit.positive
#print axioms Yulang.I143.C680.AnnotatedAudit.edited_untypable
#print axioms Yulang.I143.C680.AnnotatedAudit.same_result_with_row
#print axioms Yulang.I143.C680.AnnotatedAudit.former_check
#print axioms Yulang.I143.C680.AnnotatedAudit.former_all
#print axioms Yulang.I143.C680.AnnotatedAudit.carrying_check
#print axioms Yulang.I143.C680.AnnotatedAudit.carrying_all
