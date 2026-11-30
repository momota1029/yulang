import Yulang.GeneralDeclarativeI65I74G12TwoPositionFixture526
import Yulang.GeneralDeclarativeI65I74G11CompoundModel525

set_option maxHeartbeats 66000000
set_option maxRecDepth 57000
set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalDefault526.Fixture

open OriginalExplicit525 OriginalExplicit525.Fixture
open WholeMerge517 WholeMerge517.Fixture
open RetainedFull445 (FullProblem liftProblem)
open ResidualScope508 (appendExactRows509 decodeRowWrite509 actualWriteEquation509)
open GeneralDeclarativeWitnessReifiedViews357 (modelViews models_extend)
open GeneralNominalCenteredHeadMatPatternSemantics (eqv_refl)
open GeneralDictionaryInspectionHeads215 (tagged_scalar tag_subtype)
open CommonNominalFullCarrier (Ty Subtype subtype_refl common_union_is_join)

def defaultMixedState526 : I72.State := ⟨defaultBoundaryCore525,⟨fun _ _ _ _ => none⟩⟩
def defaultMixedProblem526 : FullProblem := liftProblem ⟨defaultMixedState526,withOneActualDefault525⟩

def largerDefaultEnd526 : Ty := .union (.base .bool) (.base .int)
def defaultModel526 (t81 t83 : Ty) : I72.Model :=
  let a n := if n = 83 then (t83,Common.rowEmpty)
    else if n = 22 then (.bottom,Common.rowEmpty)
    else if n = 23 then (largerDefaultEnd526,Common.rowEmpty)
    else frozenMixedAssignment521 (.base .str) t81 n
  ⟨a,modelViews defaultBoundaryCore525.current a,mergeFixtureModel517.nativeSyntax⟩

private theorem B6_default_lower_remains_unconstrained_below_any_type526 (t : Ty) : Subtype .bottom t := by
  intro depth
  apply (CommonNominalFullDemand.producerLe_iff_probe _ _).mpr
  intro rank env obs _
  exact CommonNominalFullDemand.probeAt_bottom rank obs

theorem actual_prefits_need_neither_target_while_the_default_argument_has_distinct_endpoints526 (t81 t83 : Ty) :
    FitsFull defaultMixedProblem526.state (defaultModel526 t81 t83) := by
  apply (fits_iff_fitsFull_liftState defaultMixedState526 _).mp
  refine ⟨models_extend (by decide +kernel) _ ⟨⟨?_,?_⟩,?_⟩,?_⟩
  · intro row mem
    change row ∈ ([] : List (PresenceNormalForm.Atom Nat)) at mem
    cases mem
  · intro row mem
    change row ∈ [(22,20),(20,23),(61,70),(70,62),(63,70),(70,64)] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact B6_default_lower_remains_unconstrained_below_any_type526 _
    · exact ((common_union_is_join (.base .bool) (.base .int) largerDefaultEnd526).mp (subtype_refl _)).1
    all_goals exact subtype_refl _
  · intro row mem
    change row ∈ normalizedPlainRows521 at mem
    simp only [normalizedPlainRows521,wholeFixtureRows517,List.take_succ_cons,List.take_zero,
      List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl <;> exact eqv_refl _
  · intro row mem
    change row ∈ [mergeFixtureOrigin517,otherFixtureOrigin517] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl <;> rfl

theorem the_chosen_default_rhs_uses_the_second_center_even_when_endpoints_and_first_argument_differ526
    (t81 t83 : Ty) :
    (defaultModel526 t81 t83).assignment 22 = (.bottom,Common.rowEmpty) ∧
    (defaultModel526 t81 t83).assignment 23 = (largerDefaultEnd526,Common.rowEmpty) ∧
    (defaultModel526 t81 t83).assignment 11 =
      (CommonNominalFullCarrier.variant fixtureTag517 fixtureWholeTy517,Common.rowEmpty) ∧
    actualWriteEquation509 (defaultModel526 t81 t83) expectedDefault526 = some (83,.base .bool) ∧
    actualWriteEquation509 (defaultModel526 t81 t83) expectedExplicit526 = some (81,compoundActualOutputTy525) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem actual_default_and_explicit_report_are_both_satisfiable_and_wrong_default_target_fails_only_after_writing526 :
    let enriched := enrichFullProblem525 defaultMixedProblem526 (sourceOutputAtlas526 onlyOneOutputDefaults525)
    ∃ rows : List (RetainedEquation enriched.old.state),
      rows.map decodeRowWrite509 = expectedMixedWrites526 ∧
      FitsFull (appendExactRows509 enriched rows).state (defaultModel526 compoundActualOutputTy525 (.base .bool)) ∧
      FitsFull defaultMixedProblem526.state (defaultModel526 compoundActualOutputTy525 (.base .int)) ∧
      ¬FitsFull (appendExactRows509 enriched rows).state (defaultModel526 compoundActualOutputTy525 (.base .int)) := by
  have source : ExactAuthoredOutputTape526 onlyOneOutputDefaults525 expectedMixedWrites526 :=
    (output_tape_checker_does_not_replace_a_body_name_target_or_output_position526 ..).mp
      a_genuine_second_position_default_and_a_different_named_explicit_share_one_ordered_tape526.1
  obtain ⟨rows,reported,exact⟩ := authored_default_and_explicit_rows_are_exactly_the_constraints_added_after_selection526
    (p := defaultMixedProblem526) onlyOneOutputDefaults525 compound_decl_is_identified525 expectedMixedWrites526 source
  refine ⟨rows,reported,?_,actual_prefits_need_neither_target_while_the_default_argument_has_distinct_endpoints526 _ _,?_⟩
  · apply (exact _).mpr
    refine ⟨actual_prefits_need_neither_target_while_the_default_argument_has_distinct_endpoints526 _ _,?_⟩
    intro w there
    change w ∈ [expectedExplicit526,expectedDefault526] at there
    simp only [List.mem_cons,List.not_mem_nil,or_false] at there
    rcases there with rfl|rfl
    · exact ⟨compoundActualOutputTy525,rfl,eqv_refl _⟩
    · exact ⟨.base .bool,rfl,eqv_refl _⟩
  · intro fitted
    obtain ⟨ty,reportedValue,eq⟩ := ((exact _).mp fitted).2 expectedDefault526
      (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have same : ty = (.base .bool : Ty) := congrArg Prod.snd (Option.some.inj
      (reportedValue.symm.trans (by rfl)))
    subst ty
    have wrong := tag_subtype (tagged_scalar .int) (tagged_scalar .bool) eq.1
    cases wrong

end Yulang.GeneralDeclarativeI65.I72.OriginalDefault526.Fixture
