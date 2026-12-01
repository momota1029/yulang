import Yulang.GeneralDeclarativeI65I74G12WhereChildFixture526
import Yulang.GeneralDeclarativeI65I74G11ActualChildOutputPostfit525

set_option maxHeartbeats 69000000
set_option maxRecDepth 62000
set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalDefault526.Fixture

open OriginalExplicit525 OriginalExplicit525.Fixture
open WholeMerge517 WholeMerge517.Fixture
open OriginalElection524
open GeneralDeclarativeWitnessReifiedViews357 (modelViews models_extend)
open GeneralNominalCommonBridge (Assignment)
open GeneralNominalCenteredHeadMatPatternSemantics (eqv_refl)
open CommonNominalFullCarrier (Ty subtype_refl)
open ResidualScope508 (appendExactRows509 decodeRowWrite509 actualWriteEquation509)
open GeneralDictionaryInspectionHeads215 (tag_subtype tagged_nominal tagged_scalar)

def fullDefaultAssignment526 (t80 t83 t89 : Ty) : Assignment := fun n =>
  if n = 83 then (t83,Common.rowEmpty) else fullOutputAssignments525 t80 t89 n

def fullDefaultModel526 (t80 t83 t89 : Ty) : I72.Model :=
  let a := fullDefaultAssignment526 t80 t83 t89
  ⟨a,modelViews fullDefaultOutputCore526.current a,mergeFixtureModel517.nativeSyntax⟩

theorem real_mixed_parent_and_child_inputs_allow_all_three_output_values_before_writes526 (t80 t83 t89 : Ty) :
    FitsFull bothDefaultOutputProblem526.state (fullDefaultModel526 t80 t83 t89) := by
  apply (fits_iff_fitsFull_liftState bothDefaultOutputState526 _).mp
  refine ⟨models_extend (by decide +kernel) _ ⟨⟨?_,?_⟩,?_⟩,?_⟩
  · intro row mem
    change row ∈ ([] : List (PresenceNormalForm.Atom Nat)) at mem
    cases mem
  · intro row mem
    change row ∈ [(22,20),(20,23),(61,70),(70,62),(63,70),(70,64)] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> exact subtype_refl _
  · intro row mem
    change row ∈ normalizedPlainRows521 at mem
    simp only [normalizedPlainRows521,wholeFixtureRows517,List.take_succ_cons,List.take_zero,
      List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl <;> exact eqv_refl _
  · intro row mem
    change row ∈ [mergeFixtureOrigin517,otherFixtureOrigin517] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl <;> rfl

theorem full_default_report_reads_original_positions_and_child_binder_not_output_targets526
    (t80 t83 t89 : Ty) :
    expectedActualParentChildDefaults526.map (actualWriteEquation509 (fullDefaultModel526 t80 t83 t89)) =
      [some (80,t89),some (81,compoundActualOutputTy525),some (83,.base .bool),
        some (89,actualChildNominalTy525)] := rfl

private theorem all_expected_default_flows_fit_in_one_model526 :
    ∀ w ∈ expectedActualParentChildDefaults526, PhysicalWriteMeans525
      (fullDefaultModel526 actualChildNominalTy525 (.base .bool) actualChildNominalTy525) w := by
  intro w there
  change w ∈ [expectedFlow0Write525,_,_,expectedDefaultChildWrite526] at there
  simp only [List.mem_cons,List.not_mem_nil,or_false] at there
  rcases there with rfl|rfl|rfl|rfl
  · exact ⟨actualChildNominalTy525,rfl,eqv_refl _⟩
  · exact ⟨compoundActualOutputTy525,rfl,eqv_refl _⟩
  · exact ⟨.base .bool,rfl,eqv_refl _⟩
  · exact ⟨actualChildNominalTy525,rfl,eqv_refl _⟩

private theorem wrong_default_child_is_impossible_with_its_real_write526 :
    ¬PhysicalWriteMeans525 (fullDefaultModel526 (.base .bool) (.base .bool) (.base .bool))
      expectedDefaultChildWrite526 := by
  rintro ⟨ty,result,equality⟩
  have exact : ty = actualChildNominalTy525 := congrArg Prod.snd (Option.some.inj (result.symm.trans (by rfl)))
  subst ty
  have no := tag_subtype (tagged_scalar .bool) (tagged_nominal 90 []) equality.1
  cases no

theorem wrong_child_model_still_satisfies_every_genuine_parent_write526 :
    ∀ w ∈ expectedActualParentChildDefaults526.take 3, PhysicalWriteMeans525
      (fullDefaultModel526 (.base .bool) (.base .bool) (.base .bool)) w := by
  intro w there
  change w ∈ [expectedFlow0Write525,_,_] at there
  simp only [List.mem_cons,List.not_mem_nil,or_false] at there
  rcases there with rfl|rfl|rfl
  · exact ⟨.base .bool,rfl,eqv_refl _⟩
  · exact ⟨compoundActualOutputTy525,rfl,eqv_refl _⟩
  · exact ⟨.base .bool,rfl,eqv_refl _⟩

theorem actual_mixed_report_has_a_shared_postfit_but_omitting_its_default_child_would_admit_a_wrong_model526 :
    ∃ (r : Checker408.Result) (chosen : Seat524) (f : SelectedOutputFrame526 bothDefaultOutputReader526 chosen),
      let children := originalWhereSource526 [fullDefaultChildOutputOriginal526]
      let enriched := enrichFullProblem525 children (sourceOutputAtlas526 f.frame)
      ∃ rows : List (RetainedEquation enriched.old.state),
        actualFullDefaultFlow526 (some (.allSafe [1])) [fullDefaultChildOutputOriginal526] = some r ∧
        rows.map decodeRowWrite509 = expectedActualParentChildDefaults526 ∧
        FitsFull (appendExactRows509 enriched rows).state
          (fullDefaultModel526 actualChildNominalTy525 (.base .bool) actualChildNominalTy525) ∧
        FitsFull bothDefaultOutputProblem526.state (fullDefaultModel526 (.base .bool) (.base .bool) (.base .bool)) ∧
        (∀ w ∈ expectedActualParentChildDefaults526.take 3, PhysicalWriteMeans525
          (fullDefaultModel526 (.base .bool) (.base .bool) (.base .bool)) w) ∧
        ¬FitsFull (appendExactRows509 enriched rows).state
          (fullDefaultModel526 (.base .bool) (.base .bool) (.base .bool)) := by
  obtain ⟨r,ran,cmp⟩ := Option.map_eq_some_iff.mp
    real_selected_parent_and_where_child_compile_explicit_and_default_bodies_without_an_old_atlas526.2.1
  have w := (WhereAssociated432.compare_writes_exact432 ..).mp (Bool.and_eq_true_iff.mp cmp).2
  have h := (the_complete_default_and_explicit_report_and_where_forest_reflect_the_original_typed_sources526 ..).mp ran
  obtain ⟨choice,f,rows,_,encoded,fits⟩ := only_the_exact_recorded_mixed_body_and_where_outputs_constrain_the_old_model526 h
  refine ⟨r,choice,f,rows,ran,encoded.trans w,?_,
    real_mixed_parent_and_child_inputs_allow_all_three_output_values_before_writes526 _ _ _,
    wrong_child_model_still_satisfies_every_genuine_parent_write526,?_⟩
  · apply (fits _).mpr
    refine ⟨real_mixed_parent_and_child_inputs_allow_all_three_output_values_before_writes526 _ _ _,?_⟩
    rw [w]; exact all_expected_default_flows_fit_in_one_model526
  · intro bad
    have exact := ((fits _).mp bad).2
    rw [w] at exact
    exact wrong_default_child_is_impossible_with_its_real_write526
      (exact expectedDefaultChildWrite526 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))

end Yulang.GeneralDeclarativeI65.I72.OriginalDefault526.Fixture
