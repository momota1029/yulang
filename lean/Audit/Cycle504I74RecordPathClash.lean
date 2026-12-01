import Yulang.GeneralDeclarativeI65I74ScopedTagBridgeReceipt504
import Yulang.GeneralDeclarativeI65I74SourceSupplyScalarRealization502

set_option maxHeartbeats 12000000

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open ScalarFixture502 (strKey502 strLedger502)
open OpenTail414.SpecX4 (fullStrProblem494 realStrModel494 real_str_point_model_fits494)
open G06Scope498
open GeneralDeclarativeHead320 (Equation)
open GeneralNominalCenteredHeadMatExpressions (Expr)
open GeneralDeclarativeWitnessLiteral349 (eqExpr)

theorem actual_released_nested_field_accepts_the_record_guard_while_root_only_cannot504 :
    checkOrdinaryRootClash504 (strLedger502 true) strKey502 ⟨[],[]⟩ = false ∧
    checkCheckedRecordLocation504 fullStrProblem494 strKey502 = true ∧
    recordG06Envelope504 (strLedger502 true) (.inr (.positiveMismatch strKey502)) (.inr ⟨[],[]⟩) = true ∧
    recordG06Envelope504 (strLedger502 false) (.inr (.positiveMismatch strKey502)) (.inr ⟨[],[]⟩) = false ∧
    recordG06Envelope504 (strLedger502 true) (.inr (.positiveMismatch strKey502)) (.inr ⟨[],[2]⟩) = false := by
  decide +kernel

theorem the_actual_nested_record_packet_has_both_model_witness_interfaces504 :
    G06OriginalModelEvidence498 realStrModel494 (strLedger502 true).allowed (.positiveMismatch strKey502) ∧
    ∃ d, LocalModelEvidence502 (strLedger502 true) realStrModel494 0 0 d .rigidMismatch := by
  constructor
  · exact checked_record_envelope_preserves_actual_raw_where_and_model_meaning504
      (strLedger502 true) (.positiveMismatch strKey502) ⟨[],[]⟩
      actual_released_nested_field_accepts_the_record_guard_while_root_only_cannot504.2.2.1
      realStrModel494 real_str_point_model_fits494
  · exact the_same_record_receipt_supplies_actual_G05_mismatch_in_each_full_fit504
      (strLedger502 true) strKey502 [] (by decide +kernel) realStrModel494
      ((fits_iff_fitsFull_liftState ..).mp real_str_point_model_fits494)

private def intLeaf504 : Expr := .primitive (.scalar .int) []
private def twoFieldWritten504 : Expr := .record 10 (.record 20 intLeaf504 (.variable 6)) (.variable 7)
private def twoFieldRows504 (inner : Nat) : List Equation :=
  [⟨0,.variable 3⟩,⟨3,.variable 0⟩,⟨3,.record 10 (.variable 4) (.variable 7)⟩,
   ⟨4,.variable 5⟩,⟨5,.record inner (.variable 1) (.variable 6)⟩]
private def atLeaf504 (x : Expr × Expr) : Bool :=
  eqExpr x.1 intLeaf504 && eqExpr x.2 (.variable 1)

theorem filtered_search_crosses_raw_cycles_and_multiple_field_actions_but_not_the_wrong_label504 :
    (filteredPairedOriginSearch504 onlyRecordField504 (twoFieldRows504 20)
      (twoFieldWritten504,.variable 0)).any atLeaf504 = true ∧
    (filteredPairedOriginSearch504 onlyRecordField504 (twoFieldRows504 21)
      (twoFieldWritten504,.variable 0)).any atLeaf504 = false ∧
    (filteredPairedOriginSearch504 onlyRecordField504 [⟨0,.variant 20 (.variable 1)⟩]
      (.variant 20 intLeaf504,.variable 0)).any atLeaf504 = false ∧
    (pairedOriginSearch503 [⟨0,.variant 20 (.variable 1)⟩]
      (.variant 20 intLeaf504,.variable 0)).any atLeaf504 = true :=
  by decide +kernel

#print axioms shared_record_path_preserves_equivalent_interpretations504
#print axioms filtered_rigid_edge_is_exactly_an_allowed_common_action504
#print axioms every_filtered_edge_is_an_original_edge504
#print axioms filtered_paths_are_original_paths504
#print axioms filtered_origin_paths_recover_two_reads_and_every_filter_decision504
#print axioms filtered_original_probes_make_one_shared_filtered_path504
#print axioms finite_filtered_search_is_exact_for_identical_allowed_action_paths504
#print axioms actual_record_location_guard_is_exact504
#print axioms a_zero_action_root_is_a_special_case_of_the_paired_record_guard504
#print axioms every_model_head_on_a_shared_record_path_has_the_expected_tag_at_the_real_site504
#print axioms backed_shared_record_clash_has_no_model_head_in_any_old_fit504
#print axioms an_exact_scope_guard_filters_only_the_original_typed_keys504
#print axioms an_independently_justified_scope_supplies_the_old_G06_conflict_interface504
#print axioms verified_record_paths_supply_the_original_G06_conflict_interface504
#print axioms the_same_record_receipt_supplies_actual_G05_mismatch_in_each_full_fit504
#print axioms checked_record_envelope_preserves_actual_raw_where_and_model_meaning504
#print axioms actual_released_nested_field_accepts_the_record_guard_while_root_only_cannot504
#print axioms the_actual_nested_record_packet_has_both_model_witness_interfaces504
#print axioms filtered_search_crosses_raw_cycles_and_multiple_field_actions_but_not_the_wrong_label504

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
