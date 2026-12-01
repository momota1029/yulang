import Yulang.GeneralDeclarativeI65I74G12IndependentModel526
import Yulang.GeneralDeclarativeI65I74G11OriginalReportPostfit525

set_option maxHeartbeats 70000000
set_option maxRecDepth 59000
set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalDefault526.Fixture

open OriginalExplicit525 OriginalExplicit525.Fixture
open WholeMerge517 WholeMerge517.Fixture
open RetainedFull445 (FullProblem liftProblem)
open ResidualScope508 (appendExactRows509 decodeRowWrite509 actualWriteEquation509)
open GeneralDeclarativeI65 (AuthoredBodyFrame393)
open GeneralDeclarativeWitnessCoverageFixture357 (prepare)
open GeneralDictionaryInspectionHeads215 (Tagged tag_subtype tagged_equivalent)
open GeneralDeclarativeHead320 (Equation)
open CommonNominalFullCarrier (Ty Equivalent variant record nominal)

def conflictDefaultBundle526 :=
  {actualDefaultBundle525 with roles :=
    ⟨0,[⟨7,2,[(76,none),(77,some (.var 0)),(78,some (.var 0))]⟩,⟨8,0,[]⟩]⟩}
def conflictDefaultEnv526 := (prepare conflictDefaultBundle526).get (by decide +kernel)
def conflictDefaultCore526 : GeneralDeclarativeI65.State :=
  {defaultBoundaryCore525 with current := {defaultBoundaryCore525.current with environment := conflictDefaultEnv526}}
def conflictDefaultReq526 : I72.Request :=
  {withOneActualDefault525 with demand :=
    {withOneActualDefault525.demand with outputs := [⟨77,83⟩,⟨78,83⟩]}}
def conflictDefaultState526 : I72.State := ⟨conflictDefaultCore526,⟨fun _ _ _ _ => none⟩⟩
def conflictDefaultProblem526 : FullProblem := liftProblem ⟨conflictDefaultState526,conflictDefaultReq526⟩
def conflictDefaultFrame526 : AuthoredBodyFrame393 conflictDefaultCore526 conflictDefaultReq526 :=
  ⟨1,compoundDecl525,rfl,by decide +kernel,compoundFrame525.placement,compoundFrame525.input⟩

def conflictWriteExplicit526 : Check408.Write := {expectedExplicit526 with target := ⟨77,83⟩}
def conflictWriteDefault526 : Check408.Write :=
  ⟨[710],1,1,⟨78,83⟩,.default 7 78 (.var 0),.node 0 [0,11,11,11] []⟩
def conflictWrites526 : List Check408.Write := [conflictWriteExplicit526,conflictWriteDefault526]

theorem different_output_names_sharing_one_target_do_not_override_each_other526 :
    checkAuthoredOutputs526 conflictDefaultFrame526 compound_decl_is_identified525 conflictWrites526 = true ∧
    checkAuthoredOutputs526 conflictDefaultFrame526 compound_decl_is_identified525 [conflictWriteExplicit526] = false ∧
    checkAuthoredOutputs526 conflictDefaultFrame526 compound_decl_is_identified525 [conflictWriteDefault526] = false := by
  decide +kernel

def explicitValInConflict526 (m : I72.Model) : Ty :=
  variant 111 (record 55 (nominal 20 [.inl (m.assignment 70).1]) (m.assignment 31).1)

theorem both_exact_outputs_at_one_target_cannot_constrain_any_old_fitting_model_when_tags_disagree526
    (m : I72.Model) (old : FitsFull conflictDefaultProblem526.state m) :
    ¬ (PhysicalWriteMeans525 m conflictWriteExplicit526 ∧ PhysicalWriteMeans525 m conflictWriteDefault526) := by
  have explicitEq : actualWriteEquation509 m conflictWriteExplicit526 = some (83,explicitValInConflict526 m) := rfl
  have defaultEq : actualWriteEquation509 m conflictWriteDefault526 = some (83,(m.assignment 11).1) := rfl
  apply differently_valued_original_writes_to_one_target_cannot_both_hold_in_a_postfit525 m
    conflictWriteExplicit526 conflictWriteDefault526 rfl _ _ explicitEq defaultEq
  intro equiv
  have literal : (⟨11,.variant fixtureTag517 (.variable 31)⟩ : Equation) ∈ conflictDefaultCore526.current.ordinary.equations :=
    List.mem_cons_of_mem _ List.mem_cons_self
  have known := old.1.1.1.2 _ literal
  change Equivalent (m.assignment 11).1 (variant fixtureTag517 (m.assignment 31).1) at known
  have explicitTag : Tagged (explicitValInConflict526 m) (.variant 111) := by intro e; rfl
  have defaultTag : Tagged (variant fixtureTag517 (m.assignment 31).1) (.variant fixtureTag517) := by intro e; rfl
  have falseTags := CommonNominalFullDemand.Head.variant.inj
    (tag_subtype explicitTag (tagged_equivalent known defaultTag) equiv.1)
  exact (by decide +kernel : 111 ≠ fixtureTag517) falseTags

theorem physical_writer_preserves_both_conflicting_outputs_but_their_joint_application_has_no_postfit526 :
    let enriched := enrichFullProblem525 conflictDefaultProblem526 (sourceOutputAtlas526 conflictDefaultFrame526)
    ∃ rows : List (RetainedEquation enriched.old.state),
      rows.map decodeRowWrite509 = conflictWrites526 ∧
        ∀ m : I72.Model, ¬ FitsFull (appendExactRows509 enriched rows).state m := by
  have source : ExactAuthoredOutputTape526 conflictDefaultFrame526 conflictWrites526 :=
    (output_tape_checker_does_not_replace_a_body_name_target_or_output_position526 ..).mp
      different_output_names_sharing_one_target_do_not_override_each_other526.1
  obtain ⟨rows,code,fits⟩ := authored_default_and_explicit_rows_are_exactly_the_constraints_added_after_selection526
    (p := conflictDefaultProblem526) conflictDefaultFrame526 compound_decl_is_identified525 conflictWrites526 source
  refine ⟨rows,code,?_⟩
  intro m valid
  obtain ⟨old,observed⟩ := (fits m).mp valid
  exact both_exact_outputs_at_one_target_cannot_constrain_any_old_fitting_model_when_tags_disagree526 m old
    ⟨observed _ List.mem_cons_self,observed _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))⟩

end Yulang.GeneralDeclarativeI65.I72.OriginalDefault526.Fixture
