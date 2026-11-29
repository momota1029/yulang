import Yulang.GeneralDeclarativeI65I74G06PairedOwnerFixture501

set_option maxHeartbeats 7000000

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498.Fixture500
open GeneralDeclarativeOrigins321 (restriction)
open GeneralDeclarativeLowerKnown321 (Tag Knows)
open OpenTail414.SpecX4 (lowerViaOutputAlias495 lowerOrdinaryValue495)

private abbrev actualOrdinary501 :=
  (example500 .none).old.state.core.current.ordinary

private abbrev actualLower501 : Nat := (site500 .none).argument.lower

private theorem originalPacketStem501 :
    G06DecodedAvailabilityStem501 (receipt500 .none) (site500 .none).key packet500 (site500 .none) := by
  have no : checkG06ActualRawRoot498 (example500 .none) = false := by decide +kernel
  refine ⟨?_,rfl,rfl,by decide +kernel⟩
  intro actual
  have yes := (g06_raw_root_test_does_not_need_a_support_table498 _).mpr actual
  rw [no] at yes
  contradiction

theorem the_original_mixed_where_packet_has_the_constructor_then_alias_owner_route501 :
    G06OwnerKnowledge501 actualOrdinary501 pairedProvenance501 actualLower501 (.record 99) [88,77] := by
  have slot : actualLower501 = 2 := by decide +kernel
  rw [slot]
  refine ⟨lowerOrdinaryValue495 99,.output 88,[77],.inr ⟨rfl,rfl⟩,?_,rfl,rfl⟩
  exact .backward (o := .output 77) (.inl ⟨rfl,rfl⟩)

private theorem unknownIfOnlyLink501 :
    ∀ tag, ¬ Knows (restriction (pairedSupport501 true false)) actualLower501 tag := by
  intro tag know
  have one := paired_independent_completion_is_exact_regardless_of_release_order_duplicates_or_unknown_owners501
    true false [77] (by decide) (by decide)
  have yes : runPaired501 [77] true = true :=
    (g06_with_a_decoded_stem_exactly_the_supported_availability_bit_is_accepted501
      one (fun _ _ => false) true originalPacketStem501).mpr ⟨tag,know⟩
  have no : runPaired501 [77] true = false := by decide +kernel
  rw [no] at yes
  contradiction

private theorem unknownIfOnlyShape501 :
    ∀ tag, ¬ Knows (restriction (pairedSupport501 false true)) actualLower501 tag := by
  intro tag know
  have one := paired_independent_completion_is_exact_regardless_of_release_order_duplicates_or_unknown_owners501
    false true [88] (by decide) (by decide)
  have yes : runPaired501 [88] true = true :=
    (g06_with_a_decoded_stem_exactly_the_supported_availability_bit_is_accepted501
      one (fun _ _ => false) true originalPacketStem501).mpr ⟨tag,know⟩
  have no : runPaired501 [88] true = false := by decide +kernel
  rw [no] at yes
  contradiction

/-- Even an alternative route with a different tag or repeated obligations
must cite both owners. This is necessity for one original problem and its
independent provenance, not a new rule for candidate selection. -/
theorem every_completed_route_for_this_mixed_lower_must_really_cite_both_owners501
    {tag : Tag} {owners : List Nat}
    (route : G06OwnerKnowledge501 actualOrdinary501 pairedProvenance501 actualLower501 tag owners)
    (all : ∀ owner ∈ owners, pairedCompletion501 true true owner) :
    77 ∈ owners ∧ 88 ∈ owners := by
  constructor
  · apply Classical.byContradiction
    intro absent
    apply unknownIfOnlyShape501 tag
    apply (g06_original_lower_knowledge_iff_some_finite_owner_route_is_complete501
      (pairedSupport501 false true) _ _).mpr
    refine ⟨owners,route,?_⟩
    intro owner there
    rcases all owner there with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact False.elim (absent there)
    · exact .inr ⟨rfl,rfl⟩
  · apply Classical.byContradiction
    intro absent
    apply unknownIfOnlyLink501 tag
    apply (g06_original_lower_knowledge_iff_some_finite_owner_route_is_complete501
      (pairedSupport501 true false) _ _).mpr
    refine ⟨owners,route,?_⟩
    intro owner there
    rcases all owner there with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact .inl ⟨rfl,rfl⟩
    · exact False.elim (absent there)

#print axioms the_original_mixed_where_packet_has_the_constructor_then_alias_owner_route501
#print axioms every_completed_route_for_this_mixed_lower_must_really_cite_both_owners501

end Yulang.GeneralDeclarativeI65.I72.G06Scope498.Fixture500
