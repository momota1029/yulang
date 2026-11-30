import Yulang.GeneralDeclarativeI65I74G18Offset532
import Yulang.GeneralDeclarativeI65I74G16Regression530

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
namespace Yulang.GeneralDeclarativeI65.I72.CompletedRelease532.RealWhere
open OriginalHandoffFixture530
open OriginalHandoff530 (actualPairSource530 actualProducer530 actualSibling530 actualFull530
  traceRows530 rowWrite530 actual_two_handoffs_have_a_single_post_append_model530
  exact_original_pair_report_does_not_duplicate_two_route_references530)
open CommonRoleOutermostResolver (Summarizes)

noncomputable def wrapRoot532 : OriginalCompleted532 sameNamedRules state :=
  ⟨⟨wrapRequest,.node 218 [.node 57 [],.node 58 []],parentOutAt,
    (actualParent.outputs parentOutAt).receipt⟩,
   ⟨actualParent,_,actualParentTrace,
    .selected (.cons (.selected .nil (.selected rfl)) (.cons (.selected .nil (.selected rfl)) .nil)) (.selected rfl),
    rfl⟩⟩

noncomputable def firstWrapChild532 : OriginalCompletedOutput532 wrapRoot532 :=
  ⟨[0],containerRequest,.selected 57 [],producerPacket.event,exactProducerTrace,
    .step (actual_sibling_selected_at_literal_second_ordinal433).1 (.here _),.node 57 [],
    .selected .nil (.selected rfl),actualBinderOrigin.outputIndex⟩

noncomputable def secondWrapChild532 : OriginalCompletedOutput532 wrapRoot532 :=
  ⟨[1],siblingRequest,.selected 58 [],siblingPacket.event,exactSiblingTrace,
    .step (actual_sibling_selected_at_literal_second_ordinal433).2 (.here _),.node 58 [],
    .selected .nil (.selected rfl),actualSibling530.output⟩

theorem actual_C433_where_addresses_read_the_two_original_selected_children532 :
    readCompletedOutput532 wrapRoot532 [0] 0 = some firstWrapChild532 ∧
    readCompletedOutput532 wrapRoot532 [1] 0 = some secondWrapChild532 := by
  exact ⟨original_completed_path_and_output_are_complete_for_the_reader532 firstWrapChild532,
    original_completed_path_and_output_are_complete_for_the_reader532 secondWrapChild532⟩

theorem actual_where_receipts_have_the_same_target_but_keep_distinct_source_occurrences532 :
    firstWrapChild532.row.target = 4 ∧ secondWrapChild532.row.target = 4 ∧
    firstWrapChild532.row.occurrence = [72,0] ∧ secondWrapChild532.row.occurrence = [72,1] ∧
    FitsFull (completedPost532 (liftState state) wrapRoot532) fittingModel := by
  exact ⟨rfl,rfl,rfl,rfl,actual_two_handoffs_have_a_single_post_append_model530⟩

theorem actual_C433_literal_blocks_preserve_original_order_without_duplicate_writes532 :
    (completedPost532 (liftState state) wrapRoot532).retained.map rowWrite530 =
      [OriginalHandoff530.expectedParent530,producerPacket.retained.write,siblingPacket.retained.write] :=
  exact_original_pair_report_does_not_duplicate_two_route_references530

theorem actual_C433_output_path_cannot_be_replaced_by_a_sibling_at_the_same_target532 :
    readCompletedOutput532 wrapRoot532 [1] 0 ≠ some firstWrapChild532 := by
  rw [actual_C433_where_addresses_read_the_two_original_selected_children532.2]
  intro h
  have wrong := congrArg (·.path) (Option.some.inj h)
  cases wrong

end Yulang.GeneralDeclarativeI65.I72.CompletedRelease532.RealWhere
