import Yulang.GeneralDeclarativeI65I74G07MaterializeTape509

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open G06Scope498 (G06OriginalSite498)

def appendG06Site509 {p : FullProblem} (rows : List (RetainedEquation p.state.base))
    (s : G06OriginalSite498 p) : G06OriginalSite498 (appendExactRows509 p rows) :=
  ⟨s.index,s.frame,s.original,s.headArgument,s.headPattern,s.headAt,s.binder,s.openAt,
   s.clauseIndex,s.clause,s.clauseAt,s.whereArgument,s.argumentPattern,s.patternAt,s.usesTail,
   s.child,s.childAt,s.argument,s.argumentAt⟩

def appendSourceLedger509 {p : FullProblem} (rows : List (RetainedEquation p.state.base))
    (s : SourceLedger502 p) : SourceLedger502 (appendExactRows509 p rows) :=
  ⟨s.done,s.backed,s.table,s.frames.map (appendG06Site509 rows),s.tableAttached,s.released,s.visible⟩

def appendValueSite509 {p : FullProblem} (rows : List (RetainedEquation p.state.base))
    (a : OriginalResidualSite508 p) : OriginalResidualSite508 (appendExactRows509 p rows) :=
  ⟨a.frame,a.index,a.roster,a.headArgument,a.headPattern,a.headAt,a.input,a.inputAt,
   a.written,a.binder,a.decomposition,a.nonempty,a.distinct⟩

def appendActualUse509 {p : FullProblem} (rows : List (RetainedEquation p.state.base))
    {a : OriginalResidualSite508 p} (u : OriginalResidualUse508 a) :
    OriginalResidualUse508 (appendValueSite509 rows a) :=
  ⟨u.clauseIndex,u.clause,u.clauseAt,u.argumentIndex,u.pattern,u.patternAt,u.usesBinder,
   u.child,u.childAt,u.childArgument,u.argumentAt⟩

theorem adding_typed_output_rows_keeps_source_ledger_authority_at_the_same_location509
    {p : FullProblem} (rows : List (RetainedEquation p.state.base))
    (s : SourceLedger502 p) (a : G06OriginalSite498 p) :
    (appendSourceLedger509 rows s).allowed (appendG06Site509 rows a) ↔ s.allowed a := by
  change appendG06Site509 rows a ∈ s.frames.map (appendG06Site509 rows) ↔ a ∈ s.frames
  rw [List.mem_map]
  constructor
  · rintro ⟨x,h,equal⟩
    cases x
    cases a
    cases equal
    exact h
  · intro h
    exact ⟨a,h,rfl⟩

theorem adding_typed_outputs_keeps_independent_open_and_closed_source_paths509
    {p : FullProblem} (rows : List (RetainedEquation p.state.base)) (s : SourceLedger502 p)
    {n fs ending} (original : AuthoredEndpoint508 s n fs ending) :
    AuthoredEndpoint508 (appendSourceLedger509 rows s) n fs ending := by
  induction original with
  | known old => exact .known old
  | front h o => exact .front h o
  | through h _ tail => exact .through h tail

theorem adding_typed_outputs_keeps_the_original_residual_reads509
    {p : FullProblem} (rows : List (RetainedEquation p.state.base)) {s : SourceLedger502 p}
    {a : OriginalResidualSite508 p} {lo hi : EndpointShape508}
    (r : ResidualInputs508 s a lo hi) :
    ResidualInputs508 (appendSourceLedger509 rows s) (appendValueSite509 rows a) lo hi :=
  ⟨r.bounds,adding_typed_outputs_keeps_independent_open_and_closed_source_paths509 rows s r.lower,
    adding_typed_outputs_keeps_independent_open_and_closed_source_paths509 rows s r.upper,r.orderedLower,r.orderedUpper⟩

theorem moved_tree_does_not_change_the_original_selected_frame509 {p q d}
    (rows : List (RetainedEquation p.state.base)) (t : OriginalSelectedTree508 p q d) :
    (moveSelectedTree509 rows t).frame = t.frame := by cases t; rfl

theorem the_same_selected_report_can_be_materialized_without_editing_any_source_row509
    {p : FullProblem} (s : SourceLedger502 p)
    (k : G07Key508) (lo hi : EndpointShape508) (uKey : G07UseKey508) (r : Checker408.Result)
    (before : ExactResidualReport508 p s (.selected k lo hi uKey r)) :
    ∃ rows : List (RetainedEquation p.state.base),
      rows.map decodeRowWrite509 = r.writes ∧
      ExactRetainedResidualReport509 (appendExactRows509 p rows) (appendSourceLedger509 rows s)
        (.selected k lo hi uKey r) := by
  obtain ⟨safe,a,u,d,t,key,uKeyed,frame,sameTree,verdict,writes,reads,named,whereRead⟩ := before
  let rows := originalTreeRows509 t
  let moved := moveSelectedTree509 rows t
  refine ⟨rows,(physical_tree_rows_reencode_the_exact_preorder_writes509 t).trans writes.symm,?_⟩
  refine ⟨safe,appendValueSite509 rows a,appendActualUse509 rows u,d,moved,key,uKeyed,
    (moved_tree_does_not_change_the_original_selected_frame509 rows t).trans frame,sameTree,verdict,
    writes.trans (moved_tree_reports_the_very_same_ordered_writes509 rows t).symm,
    adding_typed_outputs_keeps_the_original_residual_reads509 rows reads,named,whereRead,?_⟩
  apply every_inserted_actual_tree_row_provides_its_same_target509
  intro eq current
  have exactRows := moving_tree_preserves_original_physical_rows509 rows t
  have belongs : eq ∈ rows := Eq.mp (congrArg (List.Mem eq) exactRows) current
  exact List.mem_append_right _ belongs

theorem after_the_original_ordered_writes_the_same_report_has_all_fit_meaning509
    {p : FullProblem} (s : SourceLedger502 p)
    (k : G07Key508) (lo hi : EndpointShape508) (uKey : G07UseKey508) (r : Checker408.Result)
    (before : ExactResidualReport508 p s (.selected k lo hi uKey r)) :
    ∃ rows : List (RetainedEquation p.state.base),
      rows.map decodeRowWrite509 = r.writes ∧
      ∀ m, FitsFull (appendExactRows509 p rows).state m →
        ExactResidualEvidence508 (appendExactRows509 p rows) (appendSourceLedger509 rows s)
          m (.selected k lo hi uKey r) := by
  obtain ⟨rows,ordered,after⟩ :=
    the_same_selected_report_can_be_materialized_without_editing_any_source_row509 s k lo hi uKey r before
  exact ⟨rows,ordered,fun m fit =>
    every_independently_retained_report_has_meaning_in_all_full_fits509 _ _ after m fit⟩

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
