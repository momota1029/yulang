import Yulang.I143PendingInterval689
import Audit.I143C689Literal

namespace Yulang.I143.C689.IntervalAudit
open Yulang.I143.C687
open Yulang.I143.C688
open C689.SymbolicAudit (positive sites A)
open LiteralAudit (literalSource)
open PendingInterval
open Yulang.Inference (Base)

def input : SymbolicEntry.Input 2 := ⟨positive.table,literalSource⟩
def receipt : Interval 2 := ⟨⟨sites,.bool⟩,A,literalSource⟩
def asBool : Fin 2 → Base := fun _ => .bool
def asInt : Fin 2 → Base := fun _ => .int

theorem pending_before_value : infer (s := 1) input = .pending receipt := rfl
theorem source_receipt : inspect input = some receipt := rfl
theorem agrees_when_bool :
    closeBase receipt asBool = some (LiteralResume.minimum 71 (.base .bool)) := rfl
theorem does_not_guess_int : closeBase receipt asInt = none := rfl

theorem existing_source_still_returns :
    infer (s := 1) positive = .prior (.symbolic (OuterSymbolic.exported SymbolicAudit.expected)) := rfl

#guard (closeBase receipt asBool).isSome && !(closeBase receipt asInt).isSome

end Yulang.I143.C689.IntervalAudit
#print axioms Yulang.I143.C689.PendingInterval.source_exact
#print axioms Yulang.I143.C689.PendingInterval.inspect_exact
#print axioms Yulang.I143.C689.PendingInterval.exact_typing
#print axioms Yulang.I143.C689.PendingInterval.model_exact
#print axioms Yulang.I143.C689.PendingInterval.closeBase_exact
#print axioms Yulang.I143.C689.PendingInterval.closeBase_principal
#print axioms Yulang.I143.C689.IntervalAudit.pending_before_value
#print axioms Yulang.I143.C689.IntervalAudit.agrees_when_bool
#print axioms Yulang.I143.C689.IntervalAudit.does_not_guess_int
#print axioms Yulang.I143.C689.IntervalAudit.existing_source_still_returns
