import Yulang.GeneralDeclarativeI65I74G11ComputedChildPostfit525
import Yulang.GeneralDeclarativeI65I74G11ChildOutputFlowFixture525
import Yulang.GeneralDeclarativeI65I74G11CompoundModel525

set_option maxHeartbeats 71000000
set_option maxRecDepth 64000
set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525.Fixture

open WholeMerge517 WholeMerge517.Fixture
open OriginalElection524
open GeneralDeclarativeWitnessReifiedViews357 (modelViews models_extend)
open GeneralNominalCommonBridge (Assignment)
open GeneralNominalCenteredHeadMatPatternSemantics (eqv_refl)
open CommonNominalFullCarrier (Ty nominal subtype_refl)
open ResidualScope508 (appendExactRows509 decodeRowWrite509 actualWriteEquation509)
open GeneralDictionaryInspectionHeads215 (tag_subtype tagged_nominal tagged_scalar)

def actualChildNominalTy525 : Ty := nominal 90 []

def fullOutputAssignments525 (t80 t89 : Ty) : Assignment :=
  fun n => if n = 89 then (t89,Common.rowEmpty)
    else compoundAssignments525 t80 compoundActualOutputTy525 compoundActualOutputTy525 n

def fullOutputModel525 (t80 t89 : Ty) : I72.Model :=
  let a := fullOutputAssignments525 t80 t89
  ⟨a,modelViews fullOutputCore525.current a,mergeFixtureModel517.nativeSyntax⟩

theorem actual_parent_and_where_child_targets_are_not_presupposed_by_the_original_input525 (t80 t89 : Ty) :
    FitsFull bothOutputProblem525.state (fullOutputModel525 t80 t89) := by
  apply (fits_iff_fitsFull_liftState bothOutputState525 _).mp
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

theorem parent_RHS_reads_the_where_child_slot_but_only_the_child_write_fixes_its_declaration_type525
    (t80 t89 : Ty) :
    actualWriteEquation509 (fullOutputModel525 t80 t89) expectedFlow0Write525 = some (80,t89) ∧
    actualWriteEquation509 (fullOutputModel525 t80 t89) expectedChildOutWrite525 =
      some (89,actualChildNominalTy525) := by
  exact ⟨rfl,rfl⟩

private theorem full_flow_fits_all_reported_outputs525 :
    ∀ w ∈ expectedFlowWrites525, PhysicalWriteMeans525
      (fullOutputModel525 actualChildNominalTy525 actualChildNominalTy525) w := by
  intro w present
  change w ∈ [expectedFlow0Write525,_,_,expectedChildOutWrite525] at present
  simp only [List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with rfl|rfl|rfl|rfl
  · exact ⟨actualChildNominalTy525,rfl,eqv_refl _⟩
  · exact ⟨compoundActualOutputTy525,rfl,eqv_refl _⟩
  · exact ⟨compoundActualOutputTy525,rfl,eqv_refl _⟩
  · exact ⟨actualChildNominalTy525,rfl,eqv_refl _⟩

private theorem old_fit_with_wrong_child_type_breaks_the_real_child_write525 :
    ¬PhysicalWriteMeans525 (fullOutputModel525 (.base .bool) (.base .bool)) expectedChildOutWrite525 := by
  rintro ⟨ty,eq,same⟩
  have h := (parent_RHS_reads_the_where_child_slot_but_only_the_child_write_fixes_its_declaration_type525
    (.base .bool) (.base .bool)).2
  have exact : ty = actualChildNominalTy525 := congrArg Prod.snd (Option.some.inj (eq.symm.trans h))
  subst ty
  have nominalAt : GeneralDictionaryInspectionHeads215.Tagged actualChildNominalTy525 (.nominal 90 0) :=
    tagged_nominal 90 []
  have impossible := tag_subtype (tagged_scalar .bool) nominalAt same.1
  cases impossible

theorem the_same_actual_computed_parent_and_child_report_admits_the_right_shared_postfit_not_the_wrong_prefit525 :
    ∃ (r : Checker408.Result) (chosen : Seat524) (f : ElectedExplicitFrame525 bothOutputReader525 chosen),
      let children := originalChildSourceProblem525 [fullChildOutputOriginal525]
      let enriched := enrichFullProblem525 children (sourceExplicitAtlas525 f.source.frame)
      ∃ rows : List (RetainedEquation enriched.old.state),
        actualOutputFlow525 [fullChildOutputOriginal525] = some r ∧
        rows.map decodeRowWrite509 = expectedFlowWrites525 ∧
        FitsFull (appendExactRows509 enriched rows).state
          (fullOutputModel525 actualChildNominalTy525 actualChildNominalTy525) ∧
        FitsFull bothOutputProblem525.state (fullOutputModel525 (.base .bool) (.base .bool)) ∧
        ¬FitsFull (appendExactRows509 enriched rows).state (fullOutputModel525 (.base .bool) (.base .bool)) := by
  obtain ⟨r,ran,comparison⟩ := Option.map_eq_some_iff.mp
    actual_where_child_and_parent_outputs_are_compiled_in_preorder_from_two_original_frames525.2.1
  have wr := (WhereAssociated432.compare_writes_exact432 ..).mp (Bool.and_eq_true_iff.mp comparison).2
  have h := (explicit_parent_and_computed_child_atlas_reconstruct_the_same_full_original_where_report525 ..).mp ran
  obtain ⟨chosen,f,rows,_,decoded,models⟩ :=
    computed_parent_and_child_outputs_apply_only_the_exact_reported_equalities525 h
  refine ⟨r,chosen,f,rows,ran,decoded.trans wr,?_,
    actual_parent_and_where_child_targets_are_not_presupposed_by_the_original_input525 _ _,?_⟩
  · apply (models _).mpr
    refine ⟨actual_parent_and_where_child_targets_are_not_presupposed_by_the_original_input525 _ _,?_⟩
    rw [wr]
    exact full_flow_fits_all_reported_outputs525
  · intro bad
    have all := ((models _).mp bad).2
    rw [wr] at all
    exact old_fit_with_wrong_child_type_breaks_the_real_child_write525
      (all expectedChildOutWrite525 (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_self ..))))

end Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525.Fixture
