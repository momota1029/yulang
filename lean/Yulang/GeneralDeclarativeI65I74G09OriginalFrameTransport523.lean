import Yulang.GeneralDeclarativeI65I74G09FrameCatalogue523
import Yulang.GeneralDeclarativeI65I74G09SiblingReplayAfterAppend523

set_option maxHeartbeats 55000000
set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522
open RetainedFull445 (FullProblem)
open ResidualScope508

def retargetG09OriginalFrame523 {p : FullProblem} {q : I72.Request}
    (added : List (RetainedEquation p.state.base)) (f : OriginalSelectedFrame509 p q) :
    OriginalSelectedFrame509 (appendExactRows509 p added) q := by
  obtain ⟨⟨base,oldRows⟩,root⟩ := p
  refine ⟨f.frame,f.tape,f.picked,f.origin,f.ordinal,f.checked,?_⟩
  have capture := f.captures
  unfold OriginalSelectedFrame509.match_1 at capture ⊢
  exact capture

def retargetG09PhysicalFrameTable523 {p : FullProblem}
    (added : List (RetainedEquation p.state.base)) (table : List (PhysicalOriginalFrame509 p)) :
    List (PhysicalOriginalFrame509 (appendExactRows509 p added)) :=
  table.map (fun x => ⟨x.1,retargetG09OriginalFrame523 added x.2⟩)

theorem b6_reconstruction_of_one_original_frame_commutes_with_retained_only_updates523
    {p : FullProblem} {q : I72.Request} (added : List (RetainedEquation p.state.base))
    (f : OriginalSelectedFrame509 p q) :
    realizeCheckedSelectedFrame509 (retargetG09OriginalFrame523 added f) =
    (realizeCheckedSelectedFrame509 f).map (retargetG09OriginalCell523 added) := by
  unfold realizeCheckedSelectedFrame509
  have same : readAllOriginalOutputs509 (p:=appendExactRows509 p added)
      (retargetG09OriginalFrame523 added f).frame (retargetG09OriginalFrame523 added f).checked =
        readAllOriginalOutputs509 (p:=p) f.frame f.checked := rfl
  rw [same]
  cases rec : readAllOriginalOutputs509 (p:=p) f.frame f.checked <;> rfl

theorem the_entire_ordered_original_frame_table_can_be_reread_after_retained_only_additions523
    {p : FullProblem} (added : List (RetainedEquation p.state.base))
    (frames : List (PhysicalOriginalFrame509 p)) :
    realizeG09PhysicalFrameTable523 (retargetG09PhysicalFrameTable523 added frames) =
      (realizeG09PhysicalFrameTable523 frames).map (retargetG09PhysicalTable523 added) := by
  induction frames with
  | nil => rfl
  | cons frame rest ih =>
    obtain ⟨q,one⟩ := frame
    change (do
      let e ← realizeCheckedSelectedFrame509 (retargetG09OriginalFrame523 added one)
      let tail ← realizeG09PhysicalFrameTable523 (retargetG09PhysicalFrameTable523 added rest)
      pure ((show PhysicalEvent509 (appendExactRows509 p added) from ⟨q,e⟩) :: tail)) = _
    rw [b6_reconstruction_of_one_original_frame_commutes_with_retained_only_updates523,ih]
    cases seen : realizeCheckedSelectedFrame509 one <;>
      cases tail : realizeG09PhysicalFrameTable523 rest <;>
      simp [realizeG09PhysicalFrameTable523,seen,tail,retargetG09PhysicalTable523]

theorem the_exact_g09_event_observations_are_unchanged_in_a_retained_only_move523
    {p : FullProblem} (added : List (RetainedEquation p.state.base))
    (table : List (PhysicalEvent509 p)) :
    checkG09TableObservations523 (retargetG09PhysicalTable523 added table) =
      checkG09TableObservations523 table := by
  simp [checkG09TableObservations523,retargetG09PhysicalTable523,List.all_map,Function.comp_def,
    compareG09EventObservation523,retargetG09OriginalCell523] <;> rfl

theorem synthesizing_the_observable_g09_sibling_wire_survives_retained_only_installation523
    {p : FullProblem} (added : List (RetainedEquation p.state.base))
    (table : List (PhysicalEvent509 p)) (owner : I72.Request) (ownerSlot whereIdx : Nat) :
    produceG09ObservedSiblingPass523 (retargetG09PhysicalTable523 added table) owner ownerSlot whereIdx =
      produceG09ObservedSiblingPass523 table owner ownerSlot whereIdx := by
  have depth := (the_table_audit_and_maximum_source_depth_survive_retained_only_updates523 added table).2
  simp only [produceG09ObservedSiblingPass523,
    the_exact_g09_event_observations_are_unchanged_in_a_retained_only_move523,depth]
  by_cases audit : checkG09TableObservations523 table = true
  · simp only [audit,ite_true,produceG09SiblingPassWire523,
      source_table_lookup_commutes_with_an_exact_retained_only_append523,
      retargetG09OriginalEventReader523,produceG09ForestWire523,
      the_generated_source_tree_wire_does_not_change_when_only_retained_rows_are_installed523]
    cases read : readOriginalEventTable509 table owner ownerSlot <;> rfl
  · simp [audit]

end Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522
