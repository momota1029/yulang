import Yulang.I143IndexedGroundSend688
import Audit.I143C688SymbolicOffer

namespace Yulang.I143.C688.GroundTableAudit
open Yulang.I143.C687
open FiniteGroundFamilies
open SymbolicAudit (first second)
open Yulang.I142.C677 (infer)
open C679.LetEta (comp_refl)

def refs := [first,second]
def aliasing : Fin 2 → Yulang.Inference.Base := fun _ => .int
def split : Fin 2 → Yulang.Inference.Base := fun i => if i = first.center then .int else .bool
def same := groundInput aliasing refs second
def across := groundInput split refs second

#guard (groundDeclarations aliasing refs).length == 1 && resolve aliasing refs first == resolve aliasing refs second
#guard (groundDeclarations split refs).length == 2 && resolve split refs first == 0 && resolve split refs second == 1
#guard [same,across].all (fun i => (infer i).alternatives.length == 1 && !(infer i).residual.isSome)

theorem expected_alias_position : resolve aliasing refs second = 0 := by cbv
theorem expected_distinct_position : resolve split refs second = 1 := by cbv
theorem aliases_check : DirectReceipt.checked same = true := by cbv
theorem across_check : DirectReceipt.checked across = true := by cbv

theorem alias_one_ground_alternative :
    PipelineImage.Image (infer same) (FixedSend.minimum (specialise aliasing second).key (value aliasing second.center)) :=
  IndexedGroundSend.actual_alternative aliasing refs second (by decide) aliases_check

theorem nonzero_index_ground_alternative :
    PipelineImage.Image (infer across) (FixedSend.minimum (specialise split second).key (value split second.center)) :=
  IndexedGroundSend.actual_alternative split refs second (by decide) across_check

end Yulang.I143.C688.GroundTableAudit

#print axioms Yulang.I143.C688.FiniteGroundFamilies.base_equivalent
#print axioms Yulang.I143.C688.FiniteGroundFamilies.code_injective
#print axioms Yulang.I143.C688.FiniteGroundFamilies.code_faithful
#print axioms Yulang.I143.C688.FiniteGroundFamilies.one_decl_per_ground_key
#print axioms Yulang.I143.C688.FiniteGroundFamilies.resolve_exact
#print axioms Yulang.I143.C688.FiniteGroundFamilies.same_class_same_position
#print axioms Yulang.I143.C688.FiniteGroundFamilies.different_class_different_position
#print axioms Yulang.I143.C688.FiniteGroundFamilies.ground_admissible
#print axioms Yulang.I143.C688.IndexedGroundSend.body_exact
#print axioms Yulang.I143.C688.IndexedGroundSend.closed_input_exact
#print axioms Yulang.I143.C688.IndexedGroundSend.actual_alternative
#print axioms Yulang.I143.C688.GroundTableAudit.aliases_check
#print axioms Yulang.I143.C688.GroundTableAudit.across_check
#print axioms Yulang.I143.C688.GroundTableAudit.alias_one_ground_alternative
#print axioms Yulang.I143.C688.GroundTableAudit.nonzero_index_ground_alternative
