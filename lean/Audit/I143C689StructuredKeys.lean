import Yulang.I143StructuredTable689
import Audit.I143C689CapturedBatch

namespace Yulang.I143.C689.StructuredAudit
open Yulang.I143.C687
open Yulang.I143.C688
open Yulang.I143.C689.SymbolicAudit (A B C)
open StructuredKeys (Shape specialise)
open StructuredTable
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)

def pairVal : Fin 2 → Shape := fun j => if j = 0 then .pair .bool .int else .pair .int .bool
def aliasVal : Fin 2 → Shape := fun _ => .arrow .int .bool
def references := [A,B,C,A]

theorem pair_order_observable :
  (specialise pairVal A).key ≠ (specialise pairVal B).key := by decide
theorem pure_arrow_aliases_after_values :
  (specialise aliasVal A).key = (specialise aliasVal B).key := rfl

#guard (classes pairVal references).length == 3
#guard (classes aliasVal references).length == 2
#guard resolve pairVal references A == 2
#guard resolve aliasVal references A == 1

theorem actual_pair_model (c : Computation) :
    Yulang.I142.C677.Declarative (input pairVal references A) c ↔
    Comp.le Common.model (FixedSend.minimum (specialise pairVal A).key (Common.pair (.base .bool) (.base .int))) c :=
  model_exact pairVal references A (by decide) c

end Yulang.I143.C689.StructuredAudit
#print axioms Yulang.I143.C689.StructuredKeys.head_probe
#print axioms Yulang.I143.C689.StructuredKeys.equivalent_iff
#print axioms Yulang.I143.C689.StructuredKeys.number_inj
#print axioms Yulang.I143.C689.StructuredKeys.faithful
#print axioms Yulang.I143.C689.StructuredTable.unique_keys
#print axioms Yulang.I143.C689.StructuredTable.admissible
#print axioms Yulang.I143.C689.StructuredTable.actual_raw
#print axioms Yulang.I143.C689.StructuredTable.receipt_same
#print axioms Yulang.I143.C689.StructuredTable.model_exact
#print axioms Yulang.I143.C689.StructuredAudit.actual_pair_model
