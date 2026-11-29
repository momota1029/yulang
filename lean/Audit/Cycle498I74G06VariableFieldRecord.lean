import Yulang.GeneralDeclarativeI65I74G06VariableFieldRecord498
import Yulang.GeneralDeclarativeI65I74TwoRoleOpenWhereFixture498
import Yulang.GeneralDeclarativeI65I74OriginalWhereExamplesFixture498
import Yulang.GeneralDeclarativeI65I74G06LocalWire498

set_option maxHeartbeats 12000000
namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open OpenTail414.SpecX4 (spanRoots494 tripletAliasRows495 tripletAliasModel495
  original_three_named_masks_have_a_fitting_model495 tripletReportTable496)
open CommonNominalFullCarrier (subtype_refl)
open GeneralNominalMaterialization (Mode)
open GeneralDeclarativeHead320 (byMode)

def realOpenShape498 : G06VariableRecordHint498 := ⟨spanRoots494,20,14⟩

theorem verified_variable_record_reconstructs_correlation_without_a_body_callback498 :
    G06CorrelatedRead498 exactSite498 :=
  g06_variable_body_builds_its_own_correlated_reads498 exactSite498 realOpenShape498 (by decide +kernel)

theorem variable_record_requires_all_original_modes_and_the_actual_field_name498 :
    checkG06VariableRecordBody498 exactSite498 realOpenShape498 = true ∧
    checkG06VariableRecordBody498 exactSite498 {realOpenShape498 with fieldBinder := 8} = false ∧
    checkG06VariableRecordBody498 exactSite498 {realOpenShape498 with root := ⟨0,4,6⟩} = false := by
  decide +kernel

theorem the_two_role_open_where_problem_has_an_actual_fitting_model498 :
    Fits sourceProblem498.old.state (tripletAliasModel495 99) := by
  have old := original_three_named_masks_have_a_fitting_model495 99
  refine ⟨⟨⟨⟨old.1.1.1.1,?_⟩,old.1.1.2⟩,?_⟩,old.2⟩
  · intro pair mem
    change pair ∈ (tripletAliasRows495 99).normal.intervals ++ [(1,4),(4,7)] at mem
    rcases List.mem_append.mp mem with fromOld|added
    · exact old.1.1.1.2 pair fromOld
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at added
      rcases added with rfl|rfl <;> exact subtype_refl _
  · intro row mem
    change row ∈ [] at mem
    cases mem

theorem actual_variable_record_and_both_where_arguments_keep_the_same_model498 :
    G06SameFrameEvidence498 (tripletAliasModel495 99) exactSite498 ∧
    (∀ mode : Mode, CommonNominalFullCarrier.Equivalent
      ((tripletAliasModel495 99).assignment (byMode realOpenShape498.root mode)).1
      (CommonNominalFullCarrier.record 20
        ((tripletAliasModel495 99).assignment (byMode (exactSite498.frame.input 14) mode)).1
        ((tripletAliasModel495 99).assignment (byMode (exactSite498.frame.input 8) mode)).1)) := by
  have fit := the_two_role_open_where_problem_has_an_actual_fitting_model498
  refine ⟨g06_real_frame_preserves_all_where_arguments_in_one_model498
    verified_variable_record_reconstructs_correlation_without_a_body_callback498 _ fit,?_⟩
  intro mode
  have exact := (g06_variable_record_head_checks_all_three_original_rows498 exactSite498 realOpenShape498).mp
    (by decide +kernel)
  exact g06_variable_record_modes_have_same_model_record_meaning498 exact _ fit mode

private def readThisPhysicalFrame498 : G06ReadFrame498 sourceProblem498 :=
  fun t => if t = [8,1,1] then some exactSite498 else none

private def actualBody498 : G06ReadCorrelation498 sourceProblem498 :=
  fun site _ => checkG06VariableRecordBody498 site realOpenShape498

private def settledExample498 (owners : List Nat) (report : G06Report498)
    (physical : List Nat := [8,1,1]) : Bool :=
  checkG06LocalWire498 sourceProblem498 (tripletReportTable496 owners)
    readThisPhysicalFrame498 (fun _ _ => false) actualBody498 report ⟨physical,[]⟩

theorem released_real_tail_changes_only_the_status_of_the_original_second_argument498 :
    settledExample498 [] (.delayed exactSite498.key) = true ∧
    settledExample498 [890] (.delayed exactSite498.key) = true ∧
    settledExample498 [77] (.ready exactSite498.key) = true ∧
    settledExample498 [77] (.delayed exactSite498.key) = false ∧
    settledExample498 [] (.ready exactSite498.key) = false ∧
    settledExample498 [77] (.ready {exactSite498.key with whereArgument := 0}) = false ∧
    settledExample498 [77] (.ready exactSite498.key) [8,0,1] = false := by
  decide +kernel

#print axioms g06_variable_record_head_checks_all_three_original_rows498
#print axioms g06_variable_modes_read_the_actual_same_captures498
#print axioms g06_variable_record_checked_original_head_constructs_deep_head498
#print axioms g06_variable_record_modes_have_same_model_record_meaning498
#print axioms g06_variable_body_builds_its_own_correlated_reads498
#print axioms verified_variable_record_reconstructs_correlation_without_a_body_callback498
#print axioms variable_record_requires_all_original_modes_and_the_actual_field_name498
#print axioms the_two_role_open_where_problem_has_an_actual_fitting_model498
#print axioms actual_variable_record_and_both_where_arguments_keep_the_same_model498
#print axioms released_real_tail_changes_only_the_status_of_the_original_second_argument498
end Yulang.GeneralDeclarativeI65.I72.G06Scope498
