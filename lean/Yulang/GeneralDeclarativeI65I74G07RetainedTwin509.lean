import Yulang.GeneralDeclarativeI65I74G07MaterializeTape509

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508.Counterexample509
open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open GeneralNominalCenteredHeadMatPatternSemantics (eqv_refl)

def authoredFixedRow509 : RetainedEquation problem509.state.base :=
  ⟨root509,parentFrame509,⟨0,by decide⟩,parentEvent509.outputs ⟨0,by decide⟩⟩

theorem that_exact_tree_writes_one_original_b6_row509 :
    originalTreeRows509 selectedTree509 = [authoredFixedRow509] := rfl

def twin509 : FullProblem :=
  appendExactRows509 problem509 (originalTreeRows509 selectedTree509)

def twinLedger509 : SourceLedger502 twin509 where
  done := ledger509.done
  backed := ledger509.backed
  table := ledger509.table
  frames := []
  tableAttached := ledger509.tableAttached
  released := ledger509.released
  visible := ledger509.visible

def twinSite509 : OriginalResidualSite508 twin509 :=
  ⟨site509.frame,site509.index,site509.roster,site509.headArgument,site509.headPattern,site509.headAt,
    site509.input,site509.inputAt,site509.written,site509.binder,site509.decomposition,site509.nonempty,site509.distinct⟩

def twinUse509 : OriginalResidualUse508 twinSite509 :=
  ⟨actualUse509.clauseIndex,actualUse509.clause,actualUse509.clauseAt,actualUse509.argumentIndex,
    actualUse509.pattern,actualUse509.patternAt,actualUse509.usesBinder,actualUse509.child,actualUse509.childAt,
    actualUse509.childArgument,actualUse509.argumentAt⟩

def twinTree509 : OriginalSelectedTree508 twin509 twin509.old.root fullDict509 :=
  moveSelectedTree509 (originalTreeRows509 selectedTree509) selectedTree509

theorem twin509_has_the_same_writes_and_only_adds_the_typed_target509 :
    exactTreeWrites508 twinTree509 = exactTreeWrites508 selectedTree509 ∧
    twin509.old = problem509.old ∧ twin509.state.retained = [authoredFixedRow509] :=
  ⟨moved_tree_reports_the_very_same_ordered_writes509 ..,rfl,that_exact_tree_writes_one_original_b6_row509⟩

theorem the_int_twin_model_really_fits_after_materialization509 :
    FitsFull twin509.state (model509 .int) := by
  apply (appending_original_target_rows_keeps_all_old_constraints509 ..).mpr
  refine ⟨both_target_assignments_fit_the_full_snapshot_with_no_retention509 .int,?_⟩
  intro row present
  rw [that_exact_tree_writes_one_original_b6_row509] at present
  obtain rfl := List.mem_singleton.mp present
  exact ⟨.base .int,every_original_root_event_emits_int_to_the_same_address509 parentEvent509
    ⟨0,by decide⟩ (model509 .int),eqv_refl _⟩

theorem the_str_countermodel_no_longer_fits_after_its_original_row_is_written509 :
    ¬ FitsFull twin509.state (model509 .str) := by
  intro fit
  obtain ⟨_,exactRows⟩ := (appending_original_target_rows_keeps_all_old_constraints509 ..).mp fit
  have found := exactRows authoredFixedRow509 (by rw [that_exact_tree_writes_one_original_b6_row509]; exact List.mem_cons_self)
  obtain ⟨v,seen,eq⟩ := found
  have obs := every_original_root_event_emits_int_to_the_same_address509 parentEvent509
    (⟨0,by decide⟩ : Fin root509.demand.outputs.length) (model509 .str)
  have h := congrArg Prod.snd (Option.some.inj (seen.symm.trans obs))
  change v = .base .int at h
  subst v
  exact str_is_not_equivalent_to_the_real_int_rhs509 eq

theorem the_identical_report_is_valid_in_the_retained_twin509 :
    ExactRetainedResidualReport509 twin509 twinLedger509 selectedReport509 := by
  refine ⟨rootSafe509,twinSite509,twinUse509,fullDict509,twinTree509,rfl,rfl,rfl,rfl,rfl,
    (moved_tree_reports_the_very_same_ordered_writes509 ..).symm,?_,?_,?_,?_⟩
  · have ep := replayed_endpoint_path_checks_the_exact_only_authored_route508
      twinLedger509 0 path509 (front509++back509) stop509 rfl
    exact ⟨⟨.refl 0,.refl 0⟩,ep,ep,rfl,rfl⟩
  · exact actual_named_where_of_the_counterexample_is_independent509.1
  · exact actual_named_where_of_the_counterexample_is_independent509.2
  · apply every_inserted_actual_tree_row_provides_its_same_target509
    intro row atTree
    change row ∈ originalTreeRows509 (moveSelectedTree509 (originalTreeRows509 selectedTree509) selectedTree509) at atTree
    rw [moving_tree_preserves_original_physical_rows509] at atTree
    exact List.mem_append_right _ atTree

theorem retention_correction_is_nonempty_and_matches_all_models509 :
    (∃ m, FitsFull twin509.state m) ∧
    ExactRetainedResidualReport509 twin509 twinLedger509 selectedReport509 ∧
    ∀ m, FitsFull twin509.state m → ExactResidualEvidence508 twin509 twinLedger509 m selectedReport509 :=
  ⟨⟨model509 .int,the_int_twin_model_really_fits_after_materialization509⟩,
    the_identical_report_is_valid_in_the_retained_twin509,fun m fit =>
      every_independently_retained_report_has_meaning_in_all_full_fits509 _ _
        the_identical_report_is_valid_in_the_retained_twin509 m fit⟩

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508.Counterexample509
