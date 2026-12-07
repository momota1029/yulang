import Yulang.I143GroundTableInvariance688
import Audit.I143C688GroundTable

namespace Yulang.I143.C688.GroundLinkAudit
open Yulang.I143.C687
open SymbolicGroundLink
open SymbolicAudit (authored first second)
open Yulang.I142.C677 (infer Declarative)
open CommonEffectRequestGeneration (Computation)

def e : Fin 2 → Yulang.Inference.Base := fun k => if k = 0 then .bool else .int
def scheme : SymbolicSend.Scheme 2 := ⟨first,SymbolicSend.body⟩
def alone := FiniteGroundFamilies.groundInput e (menu authored []) first
def together := FiniteGroundFamilies.groundInput e (menu authored [second]) first
theorem lone : project authored [] e = some alone := rfl
theorem mixed : project authored [second] e = some together := rfl
theorem lone_checked : DirectReceipt.checked alone = true := by cbv
theorem mixed_checked : DirectReceipt.checked together = true := by cbv

#guard FiniteGroundFamilies.resolve e (menu authored []) first == 0
#guard FiniteGroundFamilies.resolve e (menu authored [second]) first == 1
#guard [alone,together].all (fun i => !(infer i).residual.isSome && (infer i).alternatives.length == 1)
#guard (project SymbolicAudit.split [] e).isNone

theorem both_projected_results :
    PipelineImage.Image (infer alone) (minimum scheme e) ∧ PipelineImage.Image (infer together) (minimum scheme e) :=
  ⟨actual_projected_alternative authored scheme SymbolicAudit.accepted [] e alone lone lone_checked,
    actual_projected_alternative authored scheme SymbolicAudit.accepted [second] e together mixed mixed_checked⟩

theorem same_declarative_computations (c : Computation) :
    Declarative alone c ↔ Declarative together c :=
  declare_independent_of_outer_order authored scheme SymbolicAudit.accepted [] [second] e alone together lone mixed c

theorem actually_same_solver_outcome : infer alone = infer together :=
  GroundTableInvariance.reorder_infer_same authored scheme SymbolicAudit.accepted e [] [second] _ _ lone mixed

end Yulang.I143.C688.GroundLinkAudit

#print axioms Yulang.I143.C688.SymbolicGroundLink.lookup_references_present
#print axioms Yulang.I143.C688.SymbolicGroundLink.project_shape
#print axioms Yulang.I143.C688.SymbolicGroundLink.model_of_projected
#print axioms Yulang.I143.C688.SymbolicGroundLink.declare_independent_of_outer_order
#print axioms Yulang.I143.C688.SymbolicGroundLink.actual_projected_alternative
#print axioms Yulang.I143.C688.SymbolicGroundLink.actual_projected_principal
#print axioms Yulang.I143.C688.GroundLinkAudit.lone_checked
#print axioms Yulang.I143.C688.GroundLinkAudit.mixed_checked
#print axioms Yulang.I143.C688.GroundLinkAudit.both_projected_results
#print axioms Yulang.I143.C688.GroundLinkAudit.same_declarative_computations

#print axioms Yulang.I143.C688.GroundTableInvariance.ground_raw
#print axioms Yulang.I143.C688.GroundTableInvariance.actual_infer_same
#print axioms Yulang.I143.C688.GroundTableInvariance.direct_gate_same
#print axioms Yulang.I143.C688.GroundTableInvariance.project_infer_same
#print axioms Yulang.I143.C688.GroundTableInvariance.reorder_infer_same
#print axioms Yulang.I143.C688.GroundLinkAudit.actually_same_solver_outcome
