import Yulang.GeneralDeclarativeI65I74G07DerivedProposal510
import Yulang.GeneralDeclarativeI65I74G07PinnedSourceFixture510

set_option maxHeartbeats 30000000

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508.Counterexample509

def automaticallyProposed510 :=
  deriveOriginalProposal510 ledger509 exactPinnedSources510 2 site509.key
    originalEndpoint509 originalEndpoint509 actualUse509.key preparedWire509

def corruptDuplicateSource510 : List (PhysicalPinnedSource510 problem509) :=
  exactPinnedSources510 ++ [⟨child509,{pinnedLeaf510 with bindings := []}⟩]

theorem source_plan_generates_the_previous_original_visit_wire_without_its_input510 :
    (planVisitTree510 (locateUniquePinnedEvent510 exactPinnedSources510) 2 root509).map packVisitTree509 =
      some (packVisitTree509 orderedVisit509) := by decide +kernel

theorem end_to_end_prewrite_scope_produces_the_exact_old_target_and_occurrence510 :
    automaticallyProposed510.map (fun a =>
      a.report.writes.map fun w => (w.occurrence,w.declarationOrdinal,w.outputOrdinal,w.target.target)) =
    some [([61,4],0,0,89)] := by decide +kernel

theorem finite_plan_rejects_duplicate_exact_requests_even_when_duplicate_is_unreadable510 :
    (planVisitTree510 (locateUniquePinnedEvent510 corruptDuplicateSource510) 2 root509).isSome = false := by
  decide +kernel

theorem source_planner_never_changes_budget_exhaustion_or_missing_child_to_acceptance510 :
    (planVisitTree510 (locateUniquePinnedEvent510 exactPinnedSources510) 1 root509).isSome = false ∧
    (planVisitTree510 (locateUniquePinnedEvent510 (exactPinnedSources510.take 1)) 2 root509).isSome = false := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508.Counterexample509
