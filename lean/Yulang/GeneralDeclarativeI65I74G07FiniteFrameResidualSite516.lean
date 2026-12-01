import Yulang.GeneralDeclarativeI65I74G07FiniteFrameTreeFootprint516
import Yulang.GeneralDeclarativeI65I74G07RawWhereFootprint516

set_option maxHeartbeats 19000000
namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open GeneralDeclarativeI65 (frameWhereKids400)
open GeneralDeclarations (DeclarationChecked)
open RetainedFull445 (FullProblem)
open GeneralDeclarationPatterns (Pattern normalize variablesArgs normalizeArgs)
open SourceSupport502 (SourceLedger502)

theorem a_stripped_head_binder_is_one_of_its_original_normalized_names516
    {p fields binder} (shape : HeadFields508 p fields binder) :
    binder ∈ p.variables := by
  induction shape with
  | tail n => exact List.mem_singleton_self _
  | field k payload sub ih => exact List.mem_append_right _ ih

private theorem names_of_one_written_head_pattern_appear_in_the_normalized_input_list516
    (ps : List Pattern) {p : Pattern} (hit : p ∈ ps) {n : Nat} (hn : n ∈ (normalize p).variables) :
    n ∈ variablesArgs (normalizeArgs ps) := by
  induction ps with
  | nil => contradiction
  | cons a rest ih =>
    rcases List.mem_cons.mp hit with rfl|later
    · exact List.mem_append_left _ hn
    · exact List.mem_append_right _ (ih later)

theorem the_original_residual_binder_belongs_to_the_actual_head_footprint516
    {p : FullProblem} (a : OriginalResidualSite508 p) :
    a.binder ∈ a.frame.decl.inputNames :=
  names_of_one_written_head_pattern_appear_in_the_normalized_input_list516 a.frame.decl.head
    (List.mem_iff_getElem?.mpr ⟨a.headArgument,a.headAt⟩)
    (a_stripped_head_binder_is_one_of_its_original_normalized_names516 a.decomposition)

def restoreFiniteResidualSite516 {p : FullProblem} (a : OriginalResidualSite508 p) :
    OriginalResidualSite508 p :=
  ⟨restoreFiniteOriginalFrame516 a.frame,a.index,a.roster,a.headArgument,a.headPattern,a.headAt,
    a.input,a.inputAt,a.written,a.binder,a.decomposition,a.nonempty,a.distinct⟩

theorem restoring_finite_residual_site_keeps_the_entire_original_key516
    {p : FullProblem} (a : OriginalResidualSite508 p)
    (h : DeclarationChecked c roles a.frame.decl) :
    (restoreFiniteResidualSite516 a).key = a.key := by
  unfold OriginalResidualSite508.key
  dsimp only [restoreFiniteResidualSite516]
  rw [restored_frame_inputs_agree_at_each_authored_head_binder516 a.frame h a.binder
    (the_original_residual_binder_belongs_to_the_actual_head_footprint516 a)]
  rfl

def restoreFiniteWhereUse516 {p : FullProblem} {a : OriginalResidualSite508 p}
    (h : DeclarationChecked c roles a.frame.decl) (u : OriginalResidualUse508 a) :
    OriginalResidualUse508 (restoreFiniteResidualSite516 a) :=
  ⟨u.clauseIndex,u.clause,u.clauseAt,u.argumentIndex,u.pattern,u.patternAt,u.usesBinder,
    u.child,by
      change (frameWhereKids400 (restoreFiniteOriginalFrame516 a.frame))[u.clauseIndex]? = some u.child
      rw [restored_original_frame_keeps_every_where_occurrence_and_its_entire_demand516 a.frame h]
      exact u.childAt,u.childArgument,u.argumentAt⟩

theorem finite_where_restore_keeps_the_original_source_use_key516 {p : FullProblem}
    {a : OriginalResidualSite508 p} (h : DeclarationChecked c roles a.frame.decl)
    (u : OriginalResidualUse508 a) :
    (restoreFiniteWhereUse516 h u).key = u.key := rfl

theorem finite_residual_site_preserves_the_original_linked_input_evidence516
    {p : FullProblem} (s : SourceLedger502 p) (a : OriginalResidualSite508 p) (lo hi : EndpointShape508)
    (h : ResidualInputs508 s a lo hi) :
    ResidualInputs508 s (restoreFiniteResidualSite516 a) lo hi :=
  ⟨h.bounds,h.lower,h.upper,h.orderedLower,h.orderedUpper⟩

theorem finite_residual_site_preserves_original_named_subtraction_without_allocating_a_new_name516
    {p : FullProblem} (s : SourceLedger502 p) (a : OriginalResidualSite508 p) (lo hi : EndpointShape508)
    (checked : DeclarationChecked c roles a.frame.decl)
    (h : OriginalNamedSubtraction508 s a lo hi) :
    OriginalNamedSubtraction508 s (restoreFiniteResidualSite516 a) lo hi := by
  have slots := restored_frame_inputs_agree_at_each_authored_head_binder516 a.frame checked a.binder
    (the_original_residual_binder_belongs_to_the_actual_head_footprint516 a)
  simpa only [OriginalNamedSubtraction508,OriginalResidualSite508.labels,restoreFiniteResidualSite516,slots] using h

theorem finite_where_restore_preserves_the_raw_original_where_argument_proof516
    {p : FullProblem} {a : OriginalResidualSite508 p} (h : DeclarationChecked c roles a.frame.decl)
    (u : OriginalResidualUse508 a) (source : G07WhereInputs508 u) :
    G07WhereInputs508 (restoreFiniteWhereUse516 h u) :=
  all_original_where_argument_witnesses_transport_using_raw_capture_identity516 source
    (fun pat hp n hn =>
      (restore_finite_frame_preserves_each_capture_used_by_raw_where_source516 a.frame h u.clause
        (List.mem_iff_getElem?.mpr ⟨u.clauseIndex,u.clauseAt⟩) pat hp n hn).symm)

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
