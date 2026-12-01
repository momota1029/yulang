import Yulang.GeneralDeclarativeI65I74G11FrameAtlasCatalogue525

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525

open RetainedFull445 (FullProblem)
open GeneralDeclarativeI65 (NamedMixedOutput401)
open MergedAmbiguity522 (a_frame_table_is_realized_iff_all_its_actual_checked_frames_can_read_their_outputs523
 actual_frame_realization_keeps_each_whole_request_at_its_literal_index523)
open ResidualScope508

theorem every_list_of_original_selected_child_frames_with_independent_explicit_source_compiles525
    {p : FullProblem} (frames : List (PhysicalOriginalFrame509 p))
    (original : ∀ frame ∈ frames, ∀ i : Fin frame.1.demand.outputs.length,
      Nonempty (ExplicitSyntaxSlot525 frame.2.frame i)) :
    (enrichedSourceChildTable525 frames).isSome = true := by
  let a := sourceAtlasFromOriginalFrames525 frames
  let p' := enrichFullProblem525 p a
  let entries := frames.map (originalFrameWithEnrichedAtlas525 a)
  change (MergedAmbiguity522.realizeG09PhysicalFrameTable523 entries).isSome = true
  apply (a_frame_table_is_realized_iff_all_its_actual_checked_frames_can_read_their_outputs523 _).mpr
  intro frame inTable
  obtain ⟨old,oldHere,rfl⟩ := List.mem_map.mp inTable
  classical
  let slots (i : Fin old.1.demand.outputs.length) := Classical.choice (original old oldHere i)
  let f := (originalFrameWithEnrichedAtlas525 a old).2
  let outputs (i : Fin old.1.demand.outputs.length) :
      NamedMixedOutput401 p'.old.state.b6 f.frame i := by
    let out := citeOriginalSyntax525 old.2.checked.identified (slots i)
    have seen := any_actual_child_frame_can_compute_its_original_typed_explicit_slot_without_external_atlas525
      frames old oldHere i (slots i)
    exact liftOutputIntoAtlas525 out
      (enrich_atlas_cannot_shadow_an_independently_computed_typed_plan_with_a_different_plan525
        p.old.state.b6 a seen)
  have read := the_actual_frame_outputs_create_its_exact_original_catalogue_cell509 f outputs
  change (realizeCheckedSelectedFrame509 f).isSome = true
  simp [read]

theorem the_computed_child_catalogue_keeps_every_whole_request_in_the_exact_original_list_order525
    {p : FullProblem} (frames : List (PhysicalOriginalFrame509 p))
    (table : List (PhysicalEvent509 (enrichFullProblem525 p (sourceAtlasFromOriginalFrames525 frames))))
    (compiled : enrichedSourceChildTable525 frames = some table) :
    table.map Sigma.fst = frames.map Sigma.fst := by
  have h := (actual_frame_realization_keeps_each_whole_request_at_its_literal_index523 _ _ compiled).1
  exact h.trans (by simp only [List.map_map]; rfl)

end Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525
