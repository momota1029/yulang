import Yulang.GeneralDeclarativeI65I74G07ReplaySelectedEnvelope509
import Yulang.GeneralDeclarativeI65I74G07PreparedSelectionTests509

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open RetainedFull445 (FullProblem)
open CommonRoleOutermostResolver (Dictionary)

mutual
def originalEventPreorder509 {p q d} : OriginalSelectedTree508 p q d → List (PhysicalEvent509 p)
  | .node e selected kids => ⟨q,e,selected⟩ :: originalForestEventPreorder509 kids

def originalForestEventPreorder509 {p qs ds} : OriginalSelectedForest508 p qs ds → List (PhysicalEvent509 p)
  | .nil => []
  | .cons hd tl => originalEventPreorder509 hd ++ originalForestEventPreorder509 tl
end

mutual
theorem a_tree_listed_in_the_physical_table_is_addressed509 {p q d}
    (t : OriginalSelectedTree508 p q d) (ls : List (PhysicalEvent509 p))
    (present : ∀ e ∈ originalEventPreorder509 t, e ∈ ls) :
    OriginalTreeAddressed509 (readOriginalEventTable509 ls) t := by
  cases t with
  | node e chosen kids =>
    have atRoot := present ⟨q,e,chosen⟩ List.mem_cons_self
    obtain ⟨index,atIndex⟩ := List.mem_iff_getElem?.mp atRoot
    exact ⟨⟨index,(physical_event_table_replays_its_whole_same_request_and_no_other509 ..).mpr atIndex⟩,
      a_forest_listed_in_the_physical_table_is_addressed509 kids ls
        (fun e seen => present e (List.mem_cons_of_mem _ seen))⟩

theorem a_forest_listed_in_the_physical_table_is_addressed509 {p qs ds}
    (f : OriginalSelectedForest508 p qs ds) (ls : List (PhysicalEvent509 p))
    (present : ∀ e ∈ originalForestEventPreorder509 f, e ∈ ls) :
    OriginalForestAddressed509 (readOriginalEventTable509 ls) f := by
  cases f with
  | nil => trivial
  | cons h t =>
    exact ⟨a_tree_listed_in_the_physical_table_is_addressed509 h ls
      (fun e seen => present e (List.mem_append_left _ seen)),
      a_forest_listed_in_the_physical_table_is_addressed509 t ls
      (fun e seen => present e (List.mem_append_right _ seen))⟩
end

theorem given_any_original_tree_its_own_physical_catalogue_has_a_real_wire509 {p q d}
    (t : OriginalSelectedTree508 p q d) :
    ∃ wire, replayOriginalTree509 (readOriginalEventTable509 (originalEventPreorder509 t)) q wire =
      some ⟨d,t⟩ :=
  every_addressed_tree_replays_its_original_event_order509 _ t
    (a_tree_listed_in_the_physical_table_is_addressed509 t _ (fun _ h => h))

namespace Counterexample509

def orderedVisit509 : TreeCode509 := .node 0 (.cons (.node 1 .nil) .nil)

def cataloguedWire509 : CataloguedSelectedWire509 := ⟨orderedVisit509,preparedWire509⟩

set_option maxHeartbeats 8000000 in
theorem executable_catalogue_replays_the_exact_selected_report_only_in_the_twin509 :
    checkCataloguedSelected509 ledger509 (readOriginalEventTable509 (originalEventPreorder509 selectedTree509))
      site509.key originalEndpoint509 originalEndpoint509 actualUse509.key selectedResult509 cataloguedWire509 = false ∧
    checkCataloguedSelected509 twinLedger509 (readOriginalEventTable509 (originalEventPreorder509 twinTree509))
      site509.key originalEndpoint509 originalEndpoint509 actualUse509.key selectedResult509 cataloguedWire509 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem physical_tree_replay_rejects_missing_or_wrong_child_and_same_occurrence_with_wrong_demand509 :
    (replayOriginalTree509 (readOriginalEventTable509 (originalEventPreorder509 twinTree509))
      root509 (.node 0 .nil)).isSome = false ∧
    (replayOriginalTree509 (readOriginalEventTable509 (originalEventPreorder509 twinTree509))
      root509 (.node 0 (.cons (.node 0 .nil) .nil))).isSome = false ∧
    (replayOriginalTree509 (readOriginalEventTable509 (originalEventPreorder509 twinTree509))
      root509 (.node 0 (.cons (.node 1 .nil) (.cons (.node 1 .nil) .nil)))).isSome = false ∧
    (readOriginalEventTable509 (originalEventPreorder509 twinTree509)
      {child509 with demand := {child509.demand with outputs := [⟨76,89⟩]}} 1).isSome = false := by
  decide +kernel

end Counterexample509
end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
