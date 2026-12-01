import Yulang.GeneralDeclarativeI65I74G10MixedCatalogueExact524
import Yulang.GeneralDeclarativeI65I74G10ActualMixedInputs524

namespace Yulang.GeneralDeclarativeI65.I72.OriginalElection524.Fixture

open MergedAmbiguity522 (G09OriginalReader522)
open WholeMerge517.Fixture
open CandidateTape485

def duplicatedMixedEvidence524 : G09OriginalReader522 (frozenMixedLedger521 true) :=
  readFromMixedFrameCatalogue524 (frozenMixedLedger521 true) [realMixedFrameInput524,realMixedFrameInput524]

theorem duplicate_copies_of_one_frame_proof_do_not_become_two_original_candidates524 :
    readOriginalMarks524 duplicatedMixedEvidence524 0 (visible485 frozenMixedProblem521) =
      readOriginalMarks524 (realMixedHeadReader524 true) 0 (visible485 frozenMixedProblem521) ∧
    electOriginalSeat524 duplicatedMixedEvidence524 (some (.allSafe [1])) = some ⟨0,1,91⟩ := by
  have h : SameG10LocalMarks524 duplicatedMixedEvidence524 (realMixedHeadReader524 true) :=
    same_mixed_frame_inventory_preserves_all_g10_head_observations524 (frozenMixedLedger521 true)
      (by intro f; simp)
  exact ⟨g10_reread_has_the_same_full_physical_marks_including_refusal_under_local_observation_equality524
    h 0 (visible485 frozenMixedProblem521),
    ((g10_check_and_head_election_depend_on_marks_and_gate_not_source_proof_objects524 h
      (some (.allSafe [1])) []).2).trans
      the_real_heterogeneous_g10_head_has_its_unique_original_seat_not_a_compressed_one524.2.1⟩

end Yulang.GeneralDeclarativeI65.I72.OriginalElection524.Fixture
