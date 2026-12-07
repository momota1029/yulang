import Yulang.I143PureArmEntry689
import Audit.I143C689Discard

namespace Yulang.I143.C689.PureArmAudit
open Yulang.I143.C687
open Yulang.I143.C689.SymbolicAudit (positive A sites)
open DiscardAudit (source)
open PureArmEntry

def input : SymbolicEntry.Input 2 := ⟨positive.table,source⟩
def selected : Export 2 := ⟨A,sites,source⟩
theorem actual_pure_return : infer (s := 1) input = .pureArm selected := rfl
theorem old_pending_bound_preserved :
    infer (s := 1) IntervalAudit.input = .prior (.pending IntervalAudit.receipt) := rfl
theorem old_symbolic_preserved :
    infer (s := 1) positive = .prior (.prior (.symbolic (OuterSymbolic.exported SymbolicAudit.expected))) := rfl

end Yulang.I143.C689.PureArmAudit
#print axioms Yulang.I143.C689.PureArmEntry.read_exact
#print axioms Yulang.I143.C689.PureArmEntry.inspect_exact
#print axioms Yulang.I143.C689.PureArmEntry.row_really_empty
#print axioms Yulang.I143.C689.PureArmEntry.minimum_exact
#print axioms Yulang.I143.C689.PureArmEntry.returned_scheme_exact
#print axioms Yulang.I143.C689.PureArmAudit.actual_pure_return
#print axioms Yulang.I143.C689.PureArmAudit.old_pending_bound_preserved
#print axioms Yulang.I143.C689.PureArmAudit.old_symbolic_preserved
