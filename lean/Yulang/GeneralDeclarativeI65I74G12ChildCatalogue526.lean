import Yulang.GeneralDeclarativeI65I74G12ScopedCompletion526
import Yulang.GeneralDeclarativeI65I74G11ChildCatalogueExact525

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalDefault526

open RetainedFull445 (FullProblem)
open GeneralDeclarativeI65 (B6OccurrenceAtlas401 B6MixedRhs401 NamedMixedOutput401)
open GeneralDeclarativeOutputs320 (bodyPattern)
open GeneralDeclarationPatterns (normalize)
open ResidualScope508
open OriginalExplicit525 (enrichFullProblem525 originalFrameWithEnrichedAtlas525
  liftOutputIntoAtlas525 no_other_typed_plan_can_replace_the_computed_original_syntax_plan525
  enrich_atlas_cannot_shadow_an_independently_computed_typed_plan_with_a_different_plan525)
open MergedAmbiguity522

def sourceOutputCatalogue526 {p : FullProblem} (frames : List (PhysicalOriginalFrame509 p)) :
    B6OccurrenceAtlas401 p.old.state.core :=
  ⟨fun q ord i b => frames.findSome? fun f => (sourceOutputAtlas526 f.2.frame).read q ord i b⟩

theorem typed_output_catalogue_reads_iff_an_actual_frame_at_the_same_address_reads526
    {p : FullProblem} (frames : List (PhysicalOriginalFrame509 p)) {q : I72.Request}
    (ord : Nat) (i : Fin q.demand.outputs.length) (b : GeneralDictionaryAssociatedProvenance.Body)
    (plan : B6MixedRhs401 p.old.state.core false (normalize (bodyPattern b))) :
    (sourceOutputCatalogue526 frames).read q ord i b = some plan ↔
      ∃ f ∈ frames, (sourceOutputAtlas526 f.2.frame).read q ord i b = some plan := by
  constructor
  · change frames.findSome? _ = some plan → _
    induction frames with
    | nil => intro no; cases no
    | cons f rest ih =>
      intro ran
      simp only [List.findSome?_cons] at ran
      cases hit : (sourceOutputAtlas526 f.2.frame).read q ord i b with
      | none =>
        obtain ⟨g,present,got⟩ := ih (by simpa only [hit] using ran)
        exact ⟨g,List.mem_cons_of_mem _ present,got⟩
      | some datum =>
        exact ⟨f,List.mem_cons_self,by simpa
          [no_other_typed_plan_can_replace_the_computed_original_syntax_plan525 datum plan] using hit⟩
  · rintro ⟨f,here,found⟩
    have somePlan : ((sourceOutputCatalogue526 frames).read q ord i b).isSome = true := by
      simp only [sourceOutputCatalogue526,List.isSome_findSome?,List.any_eq_true]
      exact ⟨f,here,by simp [found]⟩
    obtain ⟨other,ran⟩ := Option.isSome_iff_exists.mp somePlan
    rw [no_other_typed_plan_can_replace_the_computed_original_syntax_plan525 other plan] at ran
    exact ran

def originalWhereSource526 {p : FullProblem} (frames : List (PhysicalOriginalFrame509 p)) : FullProblem :=
  enrichFullProblem525 p (sourceOutputCatalogue526 frames)

def sourceComputedWhereTable526 {p : FullProblem} (frames : List (PhysicalOriginalFrame509 p)) :
    Option (List (PhysicalEvent509 (originalWhereSource526 frames))) :=
  realizeG09PhysicalFrameTable523 (frames.map (originalFrameWithEnrichedAtlas525 (sourceOutputCatalogue526 frames)))

theorem a_genuine_typed_default_or_explicit_child_slot_is_computed_at_its_exact_old_frame526
    {p : FullProblem} (frames : List (PhysicalOriginalFrame509 p))
    (f : PhysicalOriginalFrame509 p) (here : f ∈ frames)
    (i : Fin f.1.demand.outputs.length) (a : AuthoredOutputSlot526 f.2.frame i) :
    (sourceOutputCatalogue526 frames).read f.1 f.2.frame.ordinal i a.body = some a.plan :=
  (typed_output_catalogue_reads_iff_an_actual_frame_at_the_same_address_reads526 frames ..).mpr
    ⟨f,here,original_slot_plan_replays_only_at_its_authored_address526 f.2.checked.identified i a⟩

theorem the_computed_child_table_retains_all_original_requests_and_their_literal_order526
    {p : FullProblem} (frames : List (PhysicalOriginalFrame509 p))
    (tab : List (PhysicalEvent509 (originalWhereSource526 frames)))
    (ok : sourceComputedWhereTable526 frames = some tab) :
    tab.map Sigma.fst = frames.map Sigma.fst := by
  have h := (actual_frame_realization_keeps_each_whole_request_at_its_literal_index523 _ _ ok).1
  exact h.trans (by simp only [List.map_map]; rfl)

theorem independent_default_and_explicit_output_slots_suffice_for_the_whole_actual_child_table526
    {p : FullProblem} (frames : List (PhysicalOriginalFrame509 p))
    (available : ∀ f ∈ frames, ∀ i : Fin f.1.demand.outputs.length,
      Nonempty (AuthoredOutputSlot526 f.2.frame i)) :
    (sourceComputedWhereTable526 frames).isSome = true := by
  let a := sourceOutputCatalogue526 frames
  let children := originalWhereSource526 frames
  let entries := frames.map (originalFrameWithEnrichedAtlas525 a)
  change (realizeG09PhysicalFrameTable523 entries).isSome = true
  apply (a_frame_table_is_realized_iff_all_its_actual_checked_frames_can_read_their_outputs523 _).mpr
  intro row fromTable
  obtain ⟨old,here,rfl⟩ := List.mem_map.mp fromTable
  classical
  let slots i := Classical.choice (available old here i)
  let chosen := (originalFrameWithEnrichedAtlas525 a old).2
  let outputs (i : Fin old.1.demand.outputs.length) :
      NamedMixedOutput401 children.old.state.b6 chosen.frame i := by
    let built := atlasOutput526 old.2.checked.identified i (slots i)
    have slot := a_genuine_typed_default_or_explicit_child_slot_is_computed_at_its_exact_old_frame526 frames old here i (slots i)
    exact liftOutputIntoAtlas525 built
      (enrich_atlas_cannot_shadow_an_independently_computed_typed_plan_with_a_different_plan525 p.old.state.b6 a slot)
  have result := the_actual_frame_outputs_create_its_exact_original_catalogue_cell509 chosen outputs
  change (realizeCheckedSelectedFrame509 chosen).isSome = true
  simp [result]

end Yulang.GeneralDeclarativeI65.I72.OriginalDefault526
