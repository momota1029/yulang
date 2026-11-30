import Yulang.GeneralDeclarativeI65I74G11OriginalReportPostfit525

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525

open RetainedFull445 (FullProblem)
open GeneralDeclarativeI65 (B6OccurrenceAtlas401 B6MixedRhs401)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralDeclarativeOutputs320 (bodyPattern)
open GeneralDeclarationPatterns (normalize)
open GeneralDictionaryAssociatedProvenance (Supplies)
open ResidualScope508
open MergedAmbiguity522 (realizeG09PhysicalFrameTable523)

def sourceAtlasFromOriginalFrames525 {p : FullProblem} (frames : List (PhysicalOriginalFrame509 p)) :
    B6OccurrenceAtlas401 p.old.state.core :=
  ⟨fun q ord i body => frames.findSome? fun f => (sourceExplicitAtlas525 f.2.frame).read q ord i body⟩

private theorem catalogue_plan_lookup_is_done_iff_one_original_frame_can_read_it525
    {p : FullProblem} (frames : List (PhysicalOriginalFrame509 p)) {q : I72.Request}
    (ordinal : Nat) (i : Fin q.demand.outputs.length) (body : GeneralDictionaryAssociatedProvenance.Body)
    (typed : B6MixedRhs401 p.old.state.core false (normalize (bodyPattern body))) :
    (sourceAtlasFromOriginalFrames525 frames).read q ordinal i body = some typed ↔
      ∃ f ∈ frames, (sourceExplicitAtlas525 f.2.frame).read q ordinal i body = some typed := by
  constructor
  · intro found
    change frames.findSome? _ = some typed at found
    induction frames with
    | nil => cases found
    | cons f fs ih =>
      simp only [List.findSome?_cons] at found
      cases here : (sourceExplicitAtlas525 f.2.frame).read q ordinal i body with
      | none =>
        obtain ⟨a,old,out⟩ := ih (by simpa [here] using found)
        exact ⟨a,List.mem_cons_of_mem _ old,out⟩
      | some other =>
        have same := no_other_typed_plan_can_replace_the_computed_original_syntax_plan525 other typed
        exact ⟨f,List.mem_cons_self,by simpa [same] using here⟩
  · rintro ⟨f,member,head⟩
    have ran : ((sourceAtlasFromOriginalFrames525 frames).read q ordinal i body).isSome = true := by
      simp only [sourceAtlasFromOriginalFrames525,List.isSome_findSome?,List.any_eq_true]
      exact ⟨f,member,by simp [head]⟩
    obtain ⟨other,found⟩ := Option.isSome_iff_exists.mp ran
    rw [no_other_typed_plan_can_replace_the_computed_original_syntax_plan525 other typed] at found
    exact found

theorem frame_atlas_catalogue_cannot_derive_an_annotation_from_no_original_frame525
    {p : FullProblem} (frames : List (PhysicalOriginalFrame509 p)) {q : I72.Request}
    (ordinal : Nat) (i : Fin q.demand.outputs.length) (body : GeneralDictionaryAssociatedProvenance.Body)
    (typed : B6MixedRhs401 p.old.state.core false (normalize (bodyPattern body)))
    (has : (sourceAtlasFromOriginalFrames525 frames).read q ordinal i body = some typed) :
    ∃ f ∈ frames, q = f.1 ∧ ordinal = f.2.frame.ordinal := by
  obtain ⟨f,present,seen⟩ :=
    (catalogue_plan_lookup_is_done_iff_one_original_frame_can_read_it525 frames ordinal i body typed).mp has
  refine ⟨f,present,?_⟩
  letI := requestEq509
  by_cases req : q = f.1
  · by_cases ord : ordinal = f.2.frame.ordinal
    · exact ⟨req,ord⟩
    · rw [source_atlas_never_overwrites_another_request_or_authored_ordinal525
        f.2.frame ordinal i body (.inr ord)] at seen
      cases seen
  · rw [source_atlas_never_overwrites_another_request_or_authored_ordinal525
      f.2.frame ordinal i body (.inl req)] at seen
    cases seen

theorem any_actual_child_frame_can_compute_its_original_typed_explicit_slot_without_external_atlas525
    {p : FullProblem} (frames : List (PhysicalOriginalFrame509 p))
    (frame : PhysicalOriginalFrame509 p) (present : frame ∈ frames) (i : Fin frame.1.demand.outputs.length)
    (slot : ExplicitSyntaxSlot525 frame.2.frame i) :
    (sourceAtlasFromOriginalFrames525 frames).read frame.1 frame.2.frame.ordinal i (.explicit slot.written) =
      some slot.plan :=
  (catalogue_plan_lookup_is_done_iff_one_original_frame_can_read_it525 frames ..).mpr
    ⟨frame,present,a_typed_explicit_plan_replays_at_the_same_compiled_source_atlas_slot525 frame.2.frame
      frame.2.checked.identified i slot.written slot.source slot.plan⟩

def originalFrameWithEnrichedAtlas525 {p : FullProblem} (atlas : B6OccurrenceAtlas401 p.old.state.core)
    (frame : PhysicalOriginalFrame509 p) : PhysicalOriginalFrame509 (enrichFullProblem525 p atlas) :=
  ⟨frame.1,⟨frame.2.frame,frame.2.tape,frame.2.picked,frame.2.origin,
    frame.2.ordinal,frame.2.checked,by
      cases h : frame.2.origin.pick.head <;> simpa only [h] using frame.2.captures⟩⟩

def enrichedSourceChildTable525 {p : FullProblem} (frames : List (PhysicalOriginalFrame509 p)) :
    let atlas := sourceAtlasFromOriginalFrames525 frames
    Option (List (PhysicalEvent509 (enrichFullProblem525 p atlas))) :=
  realizeG09PhysicalFrameTable523 (frames.map (originalFrameWithEnrichedAtlas525 (sourceAtlasFromOriginalFrames525 frames)))

end Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525
