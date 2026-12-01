import Yulang.GeneralDeclarativeI65I74StreamingOriginalMixedRoster506
import Yulang.GeneralDeclarativeI65I74G06MixedFrameFixture500

set_option maxHeartbeats 38000000

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502.CompleteFixture506
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarationPatterns (Pattern)
open G06Scope498
open G06Scope498.Fixture500

private def foundBound506 (s : GeneralDeclarativeHead320.State) (a b : Nat) : Bool :=
  match readOriginalIndexedBoundPath506 s a b with
  | none => false
  | some p => GeneralDeclarativeWitnessBound349.check s a b p

private def smallBounds506 : GeneralDeclarativeHead320.State :=
  ⟨⟨[.tyLe (.var 2) (.var 3)],[(1,2)]⟩,[]⟩

theorem returned_bound_replays_transitive_mixed_indexed_steps_and_reflexivity506 :
    foundBound506 smallBounds506 1 3 = true ∧
    foundBound506 smallBounds506 3 1 = false ∧
    foundBound506 smallBounds506 91 91 = true := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

private def exploreReal506 (alter : Perturbation500) (i ord : Nat) : Bool :=
  (streamOriginalMixedRoster506 (example500 alter) i ord declaration500).isSome

theorem full_discovery_succeeds_on_the_actual_registered_mixed_candidate506 :
    exploreReal506 .none 0 0 = true ∧ exploreReal506 .none 0 1 = false ∧
    exploreReal506 .issuer 0 0 = false := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

private def needsStructuralState506 : GeneralDeclarativeI65.State :=
  let base := (example500 .none).old.state.core
  let old := base.current.ordinary
  let new : GeneralDeclarativeHead320.State :=
    {old with
      normal := {old.normal with intervals := [(39,40),(40,44),(49,50),(50,51),(41,43),(43,41)]}
      equations := [⟨40,.record 20 (.variable 41) (.variable 42)⟩,⟨50,.variable 43⟩]}
  {base with current := {base.current with ordinary := new}}

private def needsStructuralArgs506 : List Capture := [⟨39,40,44⟩,⟨49,50,51⟩,rootNative500]
private def needsStructuralPats506 : List Pattern := [.record 20 (.var 14) (.var 8),.var 14,nativeHead500]

private def wholeOnly506 : Bool :=
  let s := needsStructuralState506
  let as := needsStructuralArgs506
  let ps := needsStructuralPats506
  (readFixedMixedInMenu506 s as ps (generatedWholeNativeWireLists506 s as ps)).isSome

private def discoverStructural506 : Bool :=
  let s := needsStructuralState506
  let as := needsStructuralArgs506
  let ps := needsStructuralPats506
  (streamMixedWires506 s as ps as ps []).isSome

/-- A constructed extension of the backed native state needs a genuine
structural path: one literal whole equation forces key 41 and a second
forces 43, but the first can instead replay the retained 41↔43 endpoints.
These are changed test inputs, not a claim about the original roster tape. -/
theorem structural_discovery_accepts_a_mixed_case_the_whole_row_generator_misses506 :
    wholeOnly506 = false ∧ discoverStructural506 = true := by
  exact ⟨by decide +kernel,by decide +kernel⟩

#print axioms original_path_seed_replays_at_its_two_requested_names506
#print axioms original_seed_path_exists_exactly_for_the_old_generator506
#print axioms indexed_old_paths_compose_without_changing_their_endpoints506
#print axioms labelled_pivot_projects_to_the_existing_boolean_pivot506
#print axioms labelled_pivot_retains_real_checkable_old_paths506
#print axioms labelled_tabulation_preserves_the_bool_on_a_supported_graph506
#print axioms labelled_tabulation_does_not_invent_an_old_path506
#print axioms labelled_table_closure_has_exactly_the_old_boolean_projection506
#print axioms labelled_table_closure_keeps_each_physical_path_replayable506
#print axioms original_labelled_bound_table_represents_the_retained_graph506
#print axioms read_original_indexed_bound_path_succeeds_exactly_when_old_bound_is_true506
#print axioms returned_original_indexed_bound_is_an_actual_old_wire_path506
#print axioms a_lexical_key_of_an_old_checked_path_lies_in_finite_original_support506
#print axioms a_variable_read_can_use_an_enumerated_old_path_pair506
#print axioms a_checked_original_row_appears_at_its_actual_structural_placement506
#print axioms stored_application_variable_sequence_is_recovered_in_its_exact_order506
#print axioms original_structural_wire_catalogue_covers_each_accepted_read506
#print axioms original_structural_forest_catalogue_covers_each_accepted_forest506
#print axioms equation_alternatives_cover_every_old_checked_equation506
#print axioms original_mixed_alternatives_cover_every_successful_old_head_wire506
#print axioms complete_menu_covers_every_accepted_old_wire_list_at_its_capture506
#print axioms listed_mixed_wire_for_an_original_capture_iff_its_actual_deep_head506
#print axioms original_mixed_roster_is_exact_for_old_positive_deep_head506
#print axioms complete_original_mixed_roster_supplies_existing_positive_g05_evidence506
#print axioms streamed_mixed_plan_presence_equals_the_eager_reference506
#print axioms streamed_original_roster_is_exact_for_the_same_existing_deep_head506
#print axioms streamed_choice_supplies_the_original_g05_positive_at_one_slot506
#print axioms returned_bound_replays_transitive_mixed_indexed_steps_and_reflexivity506
#print axioms full_discovery_succeeds_on_the_actual_registered_mixed_candidate506
#print axioms structural_discovery_accepts_a_mixed_case_the_whole_row_generator_misses506

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502.CompleteFixture506
