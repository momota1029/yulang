import Yulang.I143ClauseBudget687
import Audit.I143C687CapturedBothAudit

namespace Yulang.I143.C687.BudgetAudit
open Yulang.I143.C687.StripAndOneAudit (left right)
#guard ClauseBudget.count (DirectReceipt.initial OneWeakening.input) == some 1
#guard ClauseBudget.count (DirectReceipt.initial left) == some 1
#guard ClauseBudget.count (DirectReceipt.initial right) == some 1

theorem no_spurious_solution (i : Yulang.I142.C677.Input s) :
    ClauseBudget.count (DirectReceipt.initial i) = none →
      Yulang.CommonEffectClauseNormalisation.normalise (DirectReceipt.initial i) = none := by
  intro h
  have same := ClauseBudget.exact (DirectReceipt.initial i)
  rw [h] at same
  cases checked : Yulang.CommonEffectClauseNormalisation.normalise (DirectReceipt.initial i) <;>
    simp [checked] at same ⊢

end Yulang.I143.C687.BudgetAudit

#print axioms Yulang.I143.C687.ClauseBudget.product_length
#print axioms Yulang.I143.C687.ClauseBudget.core_exact
#print axioms Yulang.I143.C687.ClauseBudget.exact
#print axioms Yulang.I143.C687.BudgetAudit.no_spurious_solution
