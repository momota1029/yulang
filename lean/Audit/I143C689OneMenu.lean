import Yulang.I143OneStructuredMenu689
import Audit.I143C689GuardedUnionBridge

namespace Yulang.I143.C689.OneMenuAudit
open Yulang.I143.C687
open Yulang.I143.C689.SymbolicAudit (positive expected A)
open OuterAudit (actual_prevaluation)
open StructuredKeys (Shape)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)

#guard StructuredProfile.shapes.length == 36

theorem any_ground_valuation (v : Fin 2 → Shape) :
    let g := StructuredTable.input v positive.table A
    ∃ z ∈ (Yulang.I142.C677.infer g).alternatives, ∃ (rr : z.RParameters) (vv : z.VParameters),
      ∀ out : Computation, Yulang.I142.C677.Declarative g out ↔ Comp.le Common.model (z.instantiate rr vv) out :=
  StructuredProfile.actual_has_principal positive (OuterSymbolic.exported expected) actual_prevaluation
    v _ (StructuredProfile.uses_returned_reference positive (OuterSymbolic.exported expected) actual_prevaluation v)
    [71] OneStructuredMenu.ready (by decide)

end Yulang.I143.C689.OneMenuAudit
#print axioms Yulang.I143.C689.OneStructuredMenu.all_36
#print axioms Yulang.I143.C689.OneStructuredMenu.ready
#print axioms Yulang.I143.C689.OneMenuAudit.any_ground_valuation
