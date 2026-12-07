import Yulang.I143SymbolicSend688
import Audit.I143C688FamilyBarrier

namespace Yulang.I143.C688.SymbolicAudit
open Yulang.I143.C687
open SymbolicSend
open SymbolicCenter (Ref GroundMatch)
open Common (Ty)
open Yulang.I141.C675 (Resolved)

def first : Ref 2 := ⟨71,0⟩
def second : Ref 2 := ⟨71,1⟩
def other : Ref 2 := ⟨72,0⟩
def authored : Source 2 := ⟨71,first,first,body⟩
def split : Source 2 := ⟨71,first,second,body⟩
def wrongDecl : Source 2 := ⟨71,other,other,body⟩
def wrongArgument : Source 2 :=
  ⟨71,first,first,.lam (.handler .all 0 (.request 0 (.lit .unit)) (.var 0) (.app (.var 1) (.var 0)))⟩

#guard (compile authored).isSome
#guard [split,wrongDecl,wrongArgument].all (fun s => !(compile s).isSome)

theorem accepted : compile authored = some ⟨first,body⟩ := rfl

theorem symbolic_int :
    Judgement authored (fun _ => .base .int) (FixedSend.minimum 71 (.base .int)) :=
  forall_instances authored _ accepted _

theorem symbolic_bool :
    Judgement authored (fun _ => .base .bool) (FixedSend.minimum 71 (.base .bool)) :=
  forall_instances authored _ accepted _

theorem one_scheme_all_semantic_types (a : Ty) :
    ∃ S ∈ (compile authored).toList, Judgement authored (fun _ => a) (instanceTy S (fun _ => a)) := by
  exact ⟨⟨first,body⟩,by simp [accepted],forall_instances authored _ accepted _⟩

theorem split_can_match_after_instantiation_but_not_uniformly :
    (∃ e, GroundMatch e first second) ∧ (∃ e, ¬ GroundMatch e first second) :=
  SymbolicCenter.same_decl_different_center_varies first second rfl (by decide)

theorem int_transfer_to_the_existing_ground_body :
    Yulang.I142.C677.Declarative (FixedSend.input 71 (.base .int)) (FixedSend.minimum 71 (.base .int)) :=
  FamilyLocalBarrier.same_source_int_survives_fixed 71

end Yulang.I143.C688.SymbolicAudit

#print axioms Yulang.I143.C688.SymbolicCenter.same_name_exact
#print axioms Yulang.I143.C688.SymbolicCenter.same_decl_different_center_varies
#print axioms Yulang.I143.C688.SymbolicCenter.rename_matches
#print axioms Yulang.I143.C688.SymbolicCenter.capture_kept
#print axioms Yulang.I143.C688.SymbolicCenter.capture_comparison
#print axioms Yulang.I143.C688.SymbolicSend.shape_exact
#print axioms Yulang.I143.C688.SymbolicSend.receipt_derived
#print axioms Yulang.I143.C688.SymbolicSend.actual_body_model
#print axioms Yulang.I143.C688.SymbolicSend.forall_instances
#print axioms Yulang.I143.C688.SymbolicSend.two_use_sites_share
#print axioms Yulang.I143.C688.SymbolicSend.common_source_ref_instantiation
#print axioms Yulang.I143.C688.SymbolicAudit.one_scheme_all_semantic_types
#print axioms Yulang.I143.C688.SymbolicAudit.split_can_match_after_instantiation_but_not_uniformly
