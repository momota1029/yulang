import Yulang.GeneralDeclarativeI65I74SourceSupply521
import Yulang.GeneralDeclarativeI65I74G07SplitSourceFixture517

set_option maxHeartbeats 35000000
namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open RetainedFull445 (FullProblem)

abbrev ChosenColumn521 (p : FullProblem) :=
  List (Sigma (ChosenHeadInput517 p))

/-- This compiles a given finite collection of source events into
two independently queried columns. It does not find the original
source events for every possible selected report. -/
def originalWinnerAndBodyColumns521 {p : FullProblem} (rows : List (PhysicalEvent509 p)) :
    ChosenColumn521 p × BodyColumn517 :=
  (rows.map (fun row => ⟨row.1,chosenHeadInput517 (cellHeader517 row.2)⟩),
   rows.map (fun row => ⟨row.1,bodyWordsOf517 row.2.1.frame⟩))

def originalFiniteChosenSupply521 {p : FullProblem} (rows : List (PhysicalEvent509 p)) :
    SeparateChosenInputs517 p :=
  let cols := originalWinnerAndBodyColumns521 rows
  ⟨physicalTableAt517 cols.1,physicalTableAt517 cols.2⟩

theorem each_given_physical_event_replays_as_its_same_chosen_head_and_body_ordinal521
    {p : FullProblem} (rows : List (PhysicalEvent509 p)) (row : PhysicalEvent509 p)
    (i : Nat) (atI : rows[i]? = some row) :
    (originalFiniteChosenSupply521 rows).chosenAt row.1 i =
      some (chosenHeadInput517 (cellHeader517 row.2)) ∧
    (originalFiniteChosenSupply521 rows).bodyAt row.1 i = some (bodyWordsOf517 row.2.1.frame) := by
  constructor <;>
    apply (physical_table_reads_just_that_original_full_request_and_slot517 ..).mpr <;>
    simp [originalWinnerAndBodyColumns521,List.getElem?_map,atI]

theorem any_supplied_finite_list_of_original_events_exhibits_the_local_split_antecedent521
    {p : FullProblem} (rows : List (PhysicalEvent509 p)) (row : PhysicalEvent509 p) (member : row ∈ rows) :
    ReadsChosenPhysicalSlot517 (originalFiniteChosenSupply521 rows) row := by
  obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp member
  have exact := each_given_physical_event_replays_as_its_same_chosen_head_and_body_ordinal521 rows row i get
  exact ⟨i,exact.1,exact.2⟩

namespace Counterexample509

def actualChosenAndBodySupply521 : SeparateChosenInputs517 problem509 :=
  originalFiniteChosenSupply521 (originalEventPreorder509 exactSeparateHeadBodyAnchor516.tree)

theorem actual_G07_expanded_supply_has_a_two_event_nonempty_instance_of_its_added_condition521 :
    ExactResidualReport508 problem509 ledger509 selectedReport509 ∧
    (originalEventPreorder509 exactSeparateHeadBodyAnchor516.tree).length = 2 ∧
    ∀ row ∈ originalEventPreorder509 exactSeparateHeadBodyAnchor516.tree,
      ReadsChosenPhysicalSlot517 actualChosenAndBodySupply521 row := by
  refine ⟨the_frozen_selected_report_has_a_real_original_tree_and_write509,rfl,?_⟩
  intro row member
  exact any_supplied_finite_list_of_original_events_exhibits_the_local_split_antecedent521 _ row member

theorem the_real_local_G07_supply_constructs_the_exact_original_report_with_its_postfit_epoch521 :
    (∃ w, checkPostwriteFlat516 ledger509 (readFromSeparateInputs517 actualChosenAndBodySupply521.asSplit)
      (.inr selectedReport509) (.inr w) = true) ∧
    FitsFull problem509.state (model509 .str) ∧
    ¬ FitsFull oldC509WriteAnchor515.post.state (model509 .str) ∧
    FitsFull oldC509WriteAnchor515.post.state (model509 .int) := by
  obtain ⟨rebuilt,_,_,addressed⟩ :=
    rebuilt_rosters_keep_the_exact_whole_report_and_match_the_split_cell_reader517
      exactSeparateHeadBodyAnchor516 actualChosenAndBodySupply521
      actual_G07_expanded_supply_has_a_two_event_nonempty_instance_of_its_added_condition521.2.2
  refine ⟨?_,(C509_is_not_a_counterexample_to_the_new_selected_epoch_and_the_postfits_are_nonempty515).1,
    (C509_is_not_a_counterexample_to_the_new_selected_epoch_and_the_postfits_are_nonempty515).2.1,
    (C509_is_not_a_counterexample_to_the_new_selected_epoch_and_the_postfits_are_nonempty515).2.2.1⟩
  apply any_addressed_exact_report_anchor_is_sufficient_for_an_unchanged_wire516
    ledger509 (readFromSeparateInputs517 actualChosenAndBodySupply521.asSplit)
    site509.key originalEndpoint509 originalEndpoint509 actualUse509.key selectedResult509
    (restoreFiniteOriginalReportAnchor516 rebuilt)
  exact (addressed_tree_iff_every_original_cell_can_be_read_at_some_slot516 ..).mpr addressed

theorem original_child_lookup_never_uses_its_parent_slot_or_the_parents_body_column521 :
    (actualChosenAndBodySupply521.chosenAt child509 0).isSome = false ∧
    (actualChosenAndBodySupply521.bodyAt child509 0).isSome = false ∧
    (actualChosenAndBodySupply521.chosenAt child509 1).isSome = true ∧
    (actualChosenAndBodySupply521.bodyAt child509 1).isSome = true := by
  decide +kernel

end Counterexample509
end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
