import Yulang.GeneralDeclarativeI65I74G17StableRefresh531
import Yulang.GeneralDeclarativeI65I74G17LiteralControls531

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000
namespace Yulang.GeneralDeclarativeI65.I72.ExactUnfinished531
open LiteralPendingFixture531

def dormantSameAddress531 : SupportWire531 :=
  ⟨oldTape531.cells ++ [⟨newAuthoredSite531,.structural⟩],resumedTape531.edges⟩

theorem same_finite_addresses_survive_a_real_independent_authored_refresh531 :
    SamePhysicalSupport531 dormantSameAddress531 resumedTape531 ∧
    rawPending531 (problem 8).state (request 8) dormantSameAddress531.table 0 = .genuinePending ∧
    rawPending531 (problem 8 [separatelyAuthored]).state (request 8) resumedTape531.table 0 = .reopenHead ∧
    (exactReport531 (problem 8 [separatelyAuthored]).state (request 8) resumedTape531 0).shape = none := by
  have unchanged : SamePhysicalSupport531 dormantSameAddress531 resumedTape531 := ⟨rfl,rfl⟩
  have held : rawPending531 (problem 8).state (request 8) dormantSameAddress531.table 0 =
      .genuinePending := by decide +kernel
  have fresh : independent531 resumedTape531.table 0 = true := by decide +kernel
  have thenOpen := withholding_the_same_pending_root_cannot_overrule_new_independent_input531
    (request 8) 0 actualNewAuthored531.keepRawGraph.symm held
      ((independent_is_authored_or_completed_at_one_original_site531 ..).mp fresh)
  exact ⟨unchanged,held,thenOpen⟩

theorem independent_original_receipt_cannot_cover_a_new_actual_raw_root_cycle531 :
    independent531 resumedTape531.table 0 = true ∧
     rawPending531 (problem 4 [separatelyAuthored]).state (request 4) resumedTape531.table 0 = .rejectK2 ∧
     (exactReport531 (problem 4 [separatelyAuthored]).state (request 4) resumedTape531 0).shape = none :=
  by decide +kernel

end Yulang.GeneralDeclarativeI65.I72.ExactUnfinished531
