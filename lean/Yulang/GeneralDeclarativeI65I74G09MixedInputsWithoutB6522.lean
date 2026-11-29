import Yulang.GeneralDeclarativeI65I74G09FiniteGroupedInput522
import Yulang.GeneralDeclarativeI65I74G08MixedFrozenFixture521

set_option maxHeartbeats 65000000
set_option maxRecDepth 52000
namespace Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522.Fixture
open RetainedFull445 (FullProblem liftProblem)
open WholeMerge517
open WholeMerge517.Fixture
open SourceSupport502 (SourceLedger502)
open CandidateTape485

/-- Same actual declaration, request and input rows. This interpretation
intentionally does not supply even one of the requested B6 annotations. -/
def mixedInputWithoutB6Problem522 : FullProblem :=
  liftProblem ⟨⟨frozenMixedCore521,⟨fun _ _ _ _ => none⟩⟩,frozenMixedRequest521⟩
def mixedInputWithoutB6Ledger522 : SourceLedger502 mixedInputWithoutB6Problem522 where
  done := (frozenMixedLedger521 true).done
  backed := (frozenMixedLedger521 true).backed
  table := (frozenMixedLedger521 true).table
  frames := []
  tableAttached := (frozenMixedLedger521 true).tableAttached
  released := (frozenMixedLedger521 true).released
  visible := (frozenMixedLedger521 true).visible

def mixedInputWithoutB6Read522 (w : List FrozenGroupWire521) :=
  readG09GroupedInput522 mixedInputWithoutB6Ledger522 frozenMixedFrame521
    frozen_mixed_parent_is_a_real_ready_source_declaration521 0 1 frozenMixedDecl521 w

theorem a_real_mixed_nonpoint_input_enters_the_candidate_tape_without_reading_a_B6_output522 :
    (mixedInputWithoutB6Read522 mixedFrozenPackets521).isSome = true ∧
    (readLiteralG08Body518 (s:=mixedInputWithoutB6Problem522.old.state) frozenMixedFrame521
      frozen_mixed_parent_is_a_real_ready_source_declaration521.identified).isSome = false ∧
    (mixedInputWithoutB6Read522 mixedFrozenPackets521.reverse).isSome = false ∧
    (mixedInputWithoutB6Read522 (mixedFrozenPackets521.take 1)).isSome = false := by
  decide +kernel

def mixedInputOnlyAssessmentReader522 : G09OriginalReader522 mixedInputWithoutB6Ledger522 :=
  fun i raw d seat =>
    checkedGroupedG09Assessment522 mixedInputWithoutB6Ledger522 frozenMixedFrame521
      frozen_mixed_parent_is_a_real_ready_source_declaration521 i raw d seat mixedFrozenPackets521

theorem no_output_annotation_was_needed_to_keep_the_only_authored_positive_input_id522 :
    (readG09OriginalRoster522 mixedInputOnlyAssessmentReader522 0 (visible485 mixedInputWithoutB6Problem522)).map
      (fun t => (t.rawOrdinals,t.canonicalIds,t.waiting)) = some ([1],[91],false) := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522.Fixture
