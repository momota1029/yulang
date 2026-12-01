import Yulang.GeneralDeclarativeI65I74G17Topology531
import Yulang.GeneralDeclarativeI65I74RawStructuralCycle496
import Yulang.GeneralDeclarativeI65I72FixedGoal402

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.ExactUnfinished531
open OpenTail414 (checkRawDemandCycle496 check_raw_demand_cycle_exact496)

def rawPending531 (s : State) (q : Request) (g : SupportTable531) (root : Nat) : ScopeVerdict531 :=
  scopedStatus531 (checkRawDemandCycle496 s.core.current.ordinary q.demand) g root

theorem an_actual_root_K2_cannot_be_hidden_by_its_unfinished_origin531
    (s : State) (q : Request) (g : SupportTable531) (r : Nat) :
    rawPending531 s q g r = .rejectK2 ↔ RootCycle s q := by
  exact (safety_is_checked_before_the_scoped_dependency_table531 ..).trans
    (check_raw_demand_cycle_exact496 ..)

theorem raw_safe_genuine_pending_is_not_a_missing_head_observation531
    (s : State) (q : Request) (g : SupportTable531) (r : Nat) :
    rawPending531 s q g r = .genuinePending ↔
      ¬ RootCycle s q ∧ ¬ Independent531 g r ∧ HasUnfinished531 g r := by
  rw [rawPending531,genuine_pending_iff_safe_supported_only_by_unfinished531]
  have h : checkRawDemandCycle496 s.core.current.ordinary q.demand = true ↔ RootCycle s q :=
    check_raw_demand_cycle_exact496 ..
  cases b : checkRawDemandCycle496 s.core.current.ordinary q.demand <;> simp_all

theorem independent_receipt_reopens_only_after_raw_safety531
    (s : State) (q : Request) (g : SupportTable531) (r : Nat) :
    rawPending531 s q g r = .reopenHead ↔ ¬ RootCycle s q ∧ Independent531 g r := by
  rw [rawPending531,independent_evidence_reopens_but_does_not_select531]
  have h : checkRawDemandCycle496 s.core.current.ordinary q.demand = true ↔ RootCycle s q :=
    check_raw_demand_cycle_exact496 ..
  cases b : checkRawDemandCycle496 s.core.current.ordinary q.demand <;> simp_all

end Yulang.GeneralDeclarativeI65.I72.ExactUnfinished531
