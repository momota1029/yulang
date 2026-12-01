import Yulang.GeneralDeclarativeI65I74G07SourceEventReader510
import Yulang.GeneralDeclarativeI65I74G07OrderedFrameFixture510

set_option maxHeartbeats 30000000

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508.Counterexample509
open GeneralDeclarativeEmissionForest322 (Placement)

def originalFixturePlacement510 : Placement := ⟨fun _ _ => ⟨70,70,70⟩,fun _ _ => 80⟩

def parentSourceInput510 : OriginalFrameInputs510 problem509 root509 :=
  ⟨originalFixturePlacement510,visibleParentChecked510,fun _ _ _ _ => none⟩

def leafSourceInput510 : OriginalFrameInputs510 problem509 child509 :=
  ⟨originalFixturePlacement510,visibleLeafChecked510,fun _ _ _ _ => none⟩

def sourceInputs510 : List (PhysicalFrameInput510 problem509) :=
  [⟨root509,parentSourceInput510⟩,⟨child509,leafSourceInput510⟩]

theorem source_enumeration_computes_the_actual_parent_capture_coordinates510 :
    (buildFrameFromOriginalSource510 parentSourceInput510).map (fun f =>
      (f.frame.ordinal,(f.frame.input 7).center,(f.frame.input 8).center,(f.frame.input 9).center)) =
      some (0,51,52,21) := by decide +kernel

theorem source_enumeration_computes_actual_leaf_and_keeps_authored_index510 :
    (buildFrameFromOriginalSource510 leafSourceInput510).map
      (fun f => (f.origin.visibleOrdinal,f.frame.ordinal,(f.frame.input 10).center)) = some (0,1,21) := by
  decide +kernel

theorem neither_a_different_request_nor_out_of_range_slot_can_reuse_inputs510 :
    (readEventsFromSourceInputs510 sourceInputs510 child509 0).isSome = false ∧
      (readEventsFromSourceInputs510 sourceInputs510 root509 2).isSome = false := by decide +kernel

def reconstructedChildWithOtherBounds510 : I72.Request :=
  ⟨[61,4,0],⟨8,[⟨0,21,0⟩],[]⟩⟩

theorem a_center_matching_head_can_reconstruct_different_original_bound_names510 :
    (buildFrameFromOriginalSource510 parentSourceInput510).map
      (fun f => let c := f.frame.names.input 9; (c.lower,c.center,c.upper)) = some (0,21,0) := by
  decide +kernel

theorem existential_head_capture_is_not_a_proof_of_original_child_identity510 :
    reconstructedChildWithOtherBounds510 ≠ child509 ∧
    readEventsFromSourceInputs510 sourceInputs510 reconstructedChildWithOtherBounds510 1 = none := by
  refine ⟨?_,rfl⟩
  intro same
  have diff := congrArg (fun q : I72.Request => (q.demand.arguments.headD ⟨0,0,0⟩).lower) same
  contradiction

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508.Counterexample509
