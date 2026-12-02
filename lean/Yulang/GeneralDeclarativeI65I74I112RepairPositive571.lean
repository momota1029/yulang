import Yulang.GeneralDeclarativeI65I74I112RepairGoal571
import Yulang.GeneralDeclarativeI65I74G13ActualGroupFixture527
import Yulang.GeneralDeclarativeI65I74G14FixtureModels528
import Yulang.GeneralDeclarativeI65I74G16Regression530
import Yulang.GeneralDeclarativeI65I74G20ActualThreeLevelCertificate550
import Yulang.GeneralDeclarativeI65I74G21ActualTypedMixedSource550
import Yulang.GeneralDeclarativeI65I74G21CheckLocalPosition550

set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
namespace Yulang.GeneralDeclarativeI65.I72.I112Repair571.Positive
open GeneralDeclarativeI65 (visible)
open GeneralDeclarativeWhere319 (Capture)
open Checker408 (Problem Result)

section G13
open GeneralDeclarativeGraphRows321 (observed shapeOf)
open GeneralDeclarativeK2Alias321 (no_nonempty_alias_only)
open OriginalCenters527 OriginalCenters527.Fixture

theorem real_group_has_no_root_cycle : ¬ RootCycle actualGroupState527 actualGroupReq527 := by
  rintro ⟨a,_,cycle⟩
  refine no_nonempty_alias_only (fun x _ head h => ?_) cycle
  obtain ⟨expr,present,_⟩ := h
  change (⟨x,expr⟩ : GeneralDeclarativeHead320.Equation) ∈ [] at present
  cases present

def groupFrame : Frame actualGroupProblem527.old :=
  ⟨actualGroupFrame527,by decide +kernel,by decide +kernel,real_group_has_no_root_cycle⟩

theorem real_group_is_repeated : actualGroupRow527.binders = [8,9,8,8,9] := rfl

theorem real_group_has_old_fit :
    FitsFull actualGroupProblem527.state (actualGroupModel527 false) :=
  both_concrete_center_assignments_fit_the_same_actual_endpoint_constraints_before_ties527 false

theorem apply_actual_group (target : OriginalRepairStage571) :
    ∃ (rows : List CenterReceipt527) (check : List CenterReceipt527 → Bool),
      ExactCenterTape527 Capture.center actualGroupRow527.binders
        actualGroupReq527.demand.arguments rows ∧ check rows = true := by
  obtain ⟨rows,check,exactRows,accepts,_⟩ :=
    target.1 actualGroupProblem527 groupFrame actualGroupRow527 rfl
  exact ⟨rows,check,exactRows,(accepts rows).mpr exactRows⟩
end G13

section G14
open OriginalProjection528 OriginalProjection528.Fixture

theorem real_projection_has_no_root_cycle : ¬ RootCycle actualState528 req528 := by
  rintro ⟨a,_,cycle⟩
  refine GeneralDeclarativeK2Alias321.no_nonempty_alias_only (fun x _ head h => ?_) cycle
  obtain ⟨expr,present,shape⟩ := h
  change (⟨x,expr⟩ : GeneralDeclarativeHead320.Equation) ∈ ordinary528.equations at present
  simp only [ordinary528,List.mem_cons,List.mem_nil_iff,or_false] at present
  rcases present with h|h
  · have v := congrArg GeneralDeclarativeHead320.Equation.right h
    change expr = _ at v
    rw [v] at shape
    cases shape
  · have v := congrArg GeneralDeclarativeHead320.Equation.right h
    change expr = _ at v
    rw [v] at shape
    cases shape

def projectFrame : Frame problem528.old :=
  ⟨actualFrame528,by decide +kernel,by decide +kernel,real_projection_has_no_root_cycle⟩

theorem real_projection_has_three_outputs : req528.demand.outputs.length = 3 := rfl

theorem real_projection_has_two_distinct_same_state_models :
    FitsFull problem528.state (realModel528 false) ∧
    FitsFull problem528.state (realModel528 true) ∧
    FitsWithProjections528 problem528 exactFixtureTape528 (realModel528 false) ∧
    ¬ FitsWithProjections528 problem528 exactFixtureTape528 (realModel528 true) := by
  have a := (both_models_fit_the_same_actual_nonpoint_record_endpoints_without_any_center_literal528 false).1
  have b := (both_models_fit_the_same_actual_nonpoint_record_endpoints_without_any_center_literal528 true).1
  have c := exact_optional_fixed_target_can_fail_after_projection_writes_with_both_other_targets_still_fitting528
  exact ⟨a,b,c.1,c.2.2⟩

theorem apply_actual_projection (target : OriginalRepairStage571) :
    ∃ (rows : List ProjectionWire528) (check : List ProjectionWire528 → Bool),
      ExactProjectionTape528 fixtureSources528 rows ∧ check rows = true := by
  obtain ⟨rows,check,exactRows,accepts,_,_⟩ :=
    target.2.1 problem528 projectFrame fixtureSources528
  exact ⟨rows,check,exactRows,(accepts rows).mpr exactRows⟩
end G14

section G16AndResult
open OriginalHandoff530 OriginalHandoffFixture530
open CommonRoleOutermostResolver (Tree Dictionary Summarizes)
open StructuralWhere428 (namedTraceWrites428)

def handoffFrame : Frame actualFull530.old :=
  ⟨wrapFrame,parent_is_sole_authored_visible432,by decide +kernel,real_parent_requested_root_is_safe432⟩

theorem real_two_routes : actualTwoRoutes530.length = 2 := rfl

theorem apply_actual_two_handoffs (target : OriginalRepairStage571) :
    ∃ check : HandoffReport530 → Bool,
      check (originalHandoffReport530 actualPairSource530 actualTwoRoutes530) = true ∧
      ∀ r ∈ actualTwoRoutes530, r.source.Means fittingModel ∧ r.receiver.Means fittingModel := by
  have nonempty : actualTwoRoutes530 ≠ [] := by
    intro empty
    have bad := congrArg List.length empty
    rw [real_two_routes] at bad
    contradiction
  obtain ⟨check,correct,_,allRoutes⟩ :=
    target.2.2.1 sameNamedRules actualFull530 handoffFrame actualPairSource530 actualTwoRoutes530 nonempty
  exact ⟨check,(correct _).mpr rfl,fun r found =>
    allRoutes r found fittingModel actual_two_handoffs_have_a_single_post_append_model530⟩

def resultProblem : Problem := ⟨state,wrapRequest⟩
def actualDictionary : Dictionary := .node 218 [.node 57 [],.node 58 []]
def expectedTree : Tree := .selected 218 [.selected 57 [],.selected 58 []]

noncomputable def resultSource : Elected sameNamedRules resultProblem where
  chosen := actualParent
  visibleOrdinal := 0
  visibleAt := by
    change (visible core wrapRequest)[0]? = some wrapDecl
    simp only [parent_is_sole_authored_visible432]
    rfl
  tree := expectedTree
  trace := actualParentTrace
  dictionary := actualDictionary
  summary :=
    .selected (.cons (.selected .nil (.selected rfl))
      (.cons (.selected .nil (.selected rfl)) .nil)) (.selected rfl)

theorem original_result_has_three_writes :
    (reportOf resultSource).writes.length = 3 := by
  change (namedTraceWrites428 actualParentTrace).length = 3
  rw [source_report_keeps_parent_then_original_sibling_order433]
  rfl

theorem original_result_occurrence_order :
    (reportOf resultSource).writes.map Check408.Write.occurrence = [[72],[72,0],[72,1]] := by
  change (namedTraceWrites428 actualParentTrace).map Check408.Write.occurrence = _
  rw [source_report_keeps_parent_then_original_sibling_order433]
  rfl

def otherDictionary : Dictionary := .node 218 [.node 58 [],.node 57 []]

noncomputable def droppedWrites : Result :=
  {reportOf resultSource with writes := []}

noncomputable def reversedWrites : Result :=
  {reportOf resultSource with writes := (reportOf resultSource).writes.reverse}

noncomputable def swappedVerdictChildren : Result :=
  {reportOf resultSource with verdict := .selected otherDictionary}

def TestsResult (check : Result → Result → Bool) : Prop :=
  check (reportOf resultSource) (reportOf resultSource) = true ∧
  check (reportOf resultSource) droppedWrites = false ∧
  check (reportOf resultSource) reversedWrites = false ∧
  check (reportOf resultSource) swappedVerdictChildren = false

theorem actual_result_case_for_exact_gate (check : Result → Result → Bool)
    (gate : ExactResultGate check) : TestsResult check := by
  refine ⟨(gate _ _ _ _).mpr ⟨rfl,rfl,rfl⟩, ?_, ?_, ?_⟩
  · cases h : check (reportOf resultSource) droppedWrites with
    | false => rfl
    | true =>
      have bad := congrArg List.length ((gate _ _ _ _).mp h).2.2
      have len : (traceTape resultSource.trace).length = 3 := original_result_has_three_writes
      rw [len] at bad
      cases bad
  · cases h : check (reportOf resultSource) reversedWrites with
    | false => rfl
    | true =>
      have eq := ((gate _ _ _ _).mp h).2.2
      change (reportOf resultSource).writes.reverse = (reportOf resultSource).writes at eq
      have sites := congrArg (List.map Check408.Write.occurrence) eq
      rw [List.map_reverse,original_result_occurrence_order] at sites
      have head := congrArg List.head? sites
      change some ([72,1] : List Nat) = some [72] at head
      have size := congrArg List.length (Option.some.inj head)
      cases size
  · cases h : check (reportOf resultSource) swappedVerdictChildren with
    | false => rfl
    | true =>
      have bad := ((gate _ _ _ _).mp h).2.1
      change CommonRoleOutermostResolver.Result.selected otherDictionary = .selected actualDictionary at bad
      have xs := (Dictionary.node.inj (CommonRoleOutermostResolver.Result.selected.inj bad)).2
      let rootOf : Dictionary → Nat := fun | .node key _ => key
      have labels := congrArg (List.map rootOf) xs
      simp only [List.map_cons,List.map_nil,rootOf,List.cons.injEq] at labels
      exact (show (58 : Nat) ≠ 57 by decide +kernel) labels.1 |>.elim

theorem apply_actual_G20_result (target : OriginalRepairStage571) :
    ∃ check : Result → Result → Bool, TestsResult check := by
  obtain ⟨check,gate⟩ := target.2.2.2.1
  exact ⟨check,actual_result_case_for_exact_gate check gate⟩

theorem apply_actual_G21_result (target : OriginalRepairStage571) :
    ∃ check : Result → Result → Bool, TestsResult check := by
  obtain ⟨check,gate,_⟩ := target.2.2.2.2
  exact ⟨check,actual_result_case_for_exact_gate check gate⟩
end G16AndResult

section G20ThreeLevel
open Yulang.G20OriginalEnd534.ActualRawThree
open GeneralDeclarativeI65 (visible)
open CommonRoleOutermostResolver (Dictionary Summarizes)

private theorem actualSelectedPrimitive {R s q tree e} (trace : SourceTrace R s q tree (some e)) :
    ∃ needs, R.elected s q e needs := by
  cases trace with
  | selected _ _ proof _ _ => exact ⟨_,proof⟩

private theorem originalEmptyForestWrites {R s qs ts} (kids : WhereForest R s qs ts)
    (empty : qs = []) : StructuralWhere428.namedForestWrites428 kids = [] := by
  cases kids with
  | nil => rfl
  | cons => cases empty

private theorem noOutputOrKidsTape {R s q tree e} (trace : SourceTrace R s q tree (some e))
    (zeroWrites : Check408.encodedEventWrites e = []) (zeroKids : e.kids = []) :
    traceTape trace = [] := by
  cases trace with
  | selected event _ _ _ branches =>
    change Check408.encodedEventWrites e ++ StructuralWhere428.namedForestWrites428 branches = []
    rw [zeroWrites,originalEmptyForestWrites branches zeroKids]
    rfl

def threeProblem : Problem := ⟨fullState,root⟩

theorem actual_three_level_report_has_exact_anchor :
    ∃ e : Elected actualLocal threeProblem, reportOf e = actualReport := by
  obtain ⟨event,⟨trace⟩,_,zeroWrites,zeroKids⟩ :=
    actual_three_level_report_has_an_original_selected_trace534
  obtain ⟨_,picked⟩ := actualSelectedPrimitive trace
  have declEq : event.frame.decl = decl := picked.2.2.1
  have seen : (visible fullState.core root)[0]? = some event.frame.decl := by
    change (visible s root)[0]? = some event.frame.decl
    rw [exact_only_visible,declEq]
    rfl
  have emptyTape : traceTape trace = [] := noOutputOrKidsTape trace zeroWrites zeroKids
  let e : Elected actualLocal threeProblem :=
    ⟨event,0,seen,actualReport.tree,trace,.node decl.id [],.selected .nil (.selected rfl)⟩
  refine ⟨e,?_⟩
  change (⟨actualReport.tree,.selected (.node decl.id []),traceTape trace⟩ : Result) = actualReport
  rw [emptyTape]
  rfl

theorem apply_actual_three_level_G20 (target : OriginalRepairStage571) :
    ∃ (check : Result → Result → Bool) (e : Elected actualLocal threeProblem),
      reportOf e = actualReport ∧ check (reportOf e) actualReport = true ∧
      check (reportOf e) {actualReport with writes := (reportOf resultSource).writes} = false := by
  obtain ⟨e,exactReport⟩ := actual_three_level_report_has_exact_anchor
  obtain ⟨check,gate⟩ := target.2.2.2.1
  refine ⟨check,e,exactReport,?_,?_⟩
  · rw [← exactReport]
    exact (gate _ _ _ _).mpr ⟨rfl,rfl,rfl⟩
  · cases run : check (reportOf e) {actualReport with writes := (reportOf resultSource).writes} with
    | false => rfl
    | true =>
      have wrong := ((gate _ _ _ _).mp run).2.2
      have wrong' : (reportOf resultSource).writes = (reportOf e).writes := wrong
      rw [exactReport] at wrong'
      have bad := congrArg List.length wrong'
      rw [original_result_has_three_writes] at bad
      cases bad

end G20ThreeLevel

section G21Raw
open Yulang.I107FixedGoals550
open Yulang.I107FixedGoals550.MixedOriginal
open Yulang.G21OriginalKind535
open Yulang.G21OriginalKind535.Actual

def rawLoc : OriginalKindWire := authoredMixedCell.physical.wire 0
def rawSite : Site := authoredMixedCell.physical.kinds[3]'(by decide +kernel)
def originalMixedRead : OriginalKindInput authoredRowState q rawLoc :=
  (readOriginalKindInput authoredRowState q rawLoc).get (by decide +kernel)

theorem actual_mixed_raw_length : intChildren.length = 4 := rfl

theorem actual_mixed_original_read (site : Site)
    (raw : GeneralDeclarationPatterns.Pattern) (code : List Nat)
    (actualRead : intChildren[site.ordinal]? = some raw)
    (actualWire : authoredMixedCell.payloads[site.ordinal]? = some code)
    (verified : checkOrderedDeclaredPosition21 authoredRowState scopedMixedPayloadSupply21
      9 intChildren left right authoredMixedCell site = true) :
    Nonempty (OriginalChild authoredRowState q rawLoc site raw code) := by
  obtain ⟨pat,leftBound,rightBound,wire,mode,actualChild,leftAt,rightAt,kind1,kind2,wireAt,payload⟩ :=
    (a_position_certificate_is_exact_for_kind_formal_and_original_lowering
      authoredRowState scopedMixedPayloadSupply21 9 intChildren left right authoredMixedCell site
      (by decide +kernel) (by decide +kernel)).mp verified
  have hraw : pat = raw := Option.some.inj (actualChild.symm.trans actualRead)
  have hwire : wire = code := Option.some.inj (wireAt.symm.trans actualWire)
  subst pat
  subst wire
  exact ⟨⟨originalMixedRead,9,intChildren,rfl,mode,actualChild,by decide +kernel,by decide +kernel,leftBound,rightBound,
    leftAt,rightAt,kind1,kind2,payload⟩⟩

def rowSite : Site := authoredMixedCell.physical.kinds[0]'(by decide +kernel)
def unusedSite : Site := authoredMixedCell.physical.kinds[1]'(by decide +kernel)
def nextUnusedSite : Site := authoredMixedCell.physical.kinds[2]'(by decide +kernel)

theorem actual_mixed_row_positive :
    Nonempty (OriginalChild authoredRowState q rawLoc rowSite (.var 6) [6,0]) :=
  actual_mixed_original_read _ _ _ rfl rfl (by decide +kernel)

theorem actual_mixed_first_unused_positive :
    Nonempty (OriginalChild authoredRowState q rawLoc unusedSite (.var 10) [0]) :=
  actual_mixed_original_read _ _ _ rfl rfl (by decide +kernel)

theorem actual_mixed_second_unused_positive :
    Nonempty (OriginalChild authoredRowState q rawLoc nextUnusedSite (.var 11) [0]) :=
  actual_mixed_original_read _ _ _ rfl rfl (by decide +kernel)

theorem actual_mixed_raw_full_positive :
    Nonempty (OriginalChild authoredRowState q rawLoc rawSite (.app 20 []) [1]) :=
  actual_mixed_original_read _ _ _ rfl rfl (by decide +kernel)

theorem actual_mixed_raw_has_old_fit :
    GeneralDeclarativeI65.Fits authoredRowState witnessModel :=
  the_original_mixed_source_with_its_explicit_row_fact_has_a_fitting_model

theorem actual_mixed_raw_wrong_child :
    ¬ Nonempty (OriginalChild authoredRowState q rawLoc rawSite (.app 21 []) [1]) := by
  rintro ⟨o⟩
  have equalRead := the_original_kind_receipt_is_unique_on_the_four_raw_ordinals o.input originalMixedRead
  have exposed : o.input.written = .app 9 intChildren := by rw [equalRead]; rfl
  obtain ⟨_,sameKids⟩ := GeneralDeclarationPatterns.Pattern.app.inj (o.written.symm.trans exposed)
  have invalid := o.originalChildAt
  rw [sameKids] at invalid
  change some (GeneralDeclarationPatterns.Pattern.app 20 []) = some (.app 21 []) at invalid
  have bad := (GeneralDeclarationPatterns.Pattern.app.inj (Option.some.inj invalid)).1
  nomatch bad

theorem apply_actual_G21_lowering (target : OriginalRepairStage571) :
    ∃ lower : ChildCheck,
      lower authoredRowState q rawLoc rowSite (.var 6) [6,0] = true ∧
      lower authoredRowState q rawLoc unusedSite (.var 10) [0] = true ∧
      lower authoredRowState q rawLoc nextUnusedSite (.var 11) [0] = true ∧
      lower authoredRowState q rawLoc rawSite (.app 20 []) [1] = true ∧
      lower authoredRowState q rawLoc rawSite (.app 21 []) [1] = false := by
  obtain ⟨_,_,lower,reflects,_⟩ := target.2.2.2.2
  refine ⟨lower,(reflects _ _ _ _ _ _).mpr actual_mixed_row_positive,
    (reflects _ _ _ _ _ _).mpr actual_mixed_first_unused_positive,
    (reflects _ _ _ _ _ _).mpr actual_mixed_second_unused_positive,
    (reflects _ _ _ _ _ _).mpr actual_mixed_raw_full_positive,?_⟩
  cases h : lower authoredRowState q rawLoc rawSite (.app 21 []) [1] with
  | false => rfl
  | true => exact (actual_mixed_raw_wrong_child ((reflects _ _ _ _ _ _).mp h)).elim
end G21Raw

end Yulang.GeneralDeclarativeI65.I72.I112Repair571.Positive
