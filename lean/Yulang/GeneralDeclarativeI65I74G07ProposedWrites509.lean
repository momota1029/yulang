import Yulang.GeneralDeclarativeI65I74G07FlatRetainedEntry509
import Yulang.GeneralDeclarativeI65I74G07PostWriteScope509

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open CommonRoleOutermostResolver (Dictionary)
open GeneralDeclarativeWitnessTree349 (dictionaryTree)

def OriginalPreparedProposal509 {p : FullProblem} {d : Dictionary}
    (s : SourceLedger502 p) (a : OriginalResidualSite508 p)
    (t : OriginalSelectedTree508 p p.old.root d)
    (k : G07Key508) (lo hi : EndpointShape508) (u : G07UseKey508) (r : Checker408.Result) : Prop :=
  ¬ RootCycle p.old.state p.old.root ∧ a.key = k ∧ r.tree = dictionaryTree d ∧
  r.verdict = .selected d ∧ r.writes = exactTreeWrites508 t ∧
  ResidualInputs508 s a lo hi ∧ OriginalNamedSubtraction508 s a lo hi ∧
  ∃ use : OriginalResidualUse508 a, use.key = u ∧ G07WhereInputs508 use

private theorem full_write_membership_after_appending509 {p q d}
    (t : OriginalSelectedTree508 p q d) :
    let rows := originalTreeRows509 t
    let moved := moveSelectedTree509 rows t
    ∀ w ∈ exactTreeWrites508 moved,
      ∃ row ∈ (appendExactRows509 p rows).state.retained, decodeRowWrite509 row = w := by
  intro rows moved w member
  rw [show exactTreeWrites508 moved = exactTreeWrites508 t from
    moved_tree_reports_the_very_same_ordered_writes509 rows t,
    ← physical_tree_rows_reencode_the_exact_preorder_writes509 t] at member
  obtain ⟨row,atTree,exact⟩ := List.mem_map.mp member
  exact ⟨row,List.mem_append_right _ atTree,exact⟩

private theorem actual_use_after_adding_rows_still_refers_to_the_same_original_clause509
    {p : FullProblem} (rows : List (RetainedEquation p.state.base))
    {a : OriginalResidualSite508 p} (u : OriginalResidualUse508 (appendValueSite509 rows a)) :
    ∃ old : OriginalResidualUse508 a, old.key = u.key ∧ G07WhereInputs508 u = G07WhereInputs508 old := by
  let old : OriginalResidualUse508 a :=
    ⟨u.clauseIndex,u.clause,u.clauseAt,u.argumentIndex,u.pattern,u.patternAt,u.usesBinder,
     u.child,u.childAt,u.childArgument,u.argumentAt⟩
  exact ⟨old,rfl,rfl⟩

theorem expecting_the_same_prepared_proposal_after_its_exact_writes509
    {p : FullProblem} {d : Dictionary} (s : SourceLedger502 p) (a : OriginalResidualSite508 p)
    (t : OriginalSelectedTree508 p p.old.root d)
    (k : G07Key508) (lo hi : EndpointShape508) (u : G07UseKey508) (r : Checker408.Result) :
    let rows := originalTreeRows509 t
    IndependentPreparedSelection509 (appendSourceLedger509 rows s) (appendValueSite509 rows a)
      (moveSelectedTree509 rows t) k lo hi u r ↔ OriginalPreparedProposal509 s a t k lo hi u r := by
  intro rows
  have ordered := moved_tree_reports_the_very_same_ordered_writes509 rows t
  constructor
  · rintro ⟨safe,key,tree,verdict,writes,_,read,named,use,keyed,inputs⟩
    obtain ⟨old,sameKey,sameInput⟩ := actual_use_after_adding_rows_still_refers_to_the_same_original_clause509 rows use
    exact ⟨safe,key,tree,verdict,writes.trans ordered,
      ⟨read.bounds,output_rows_do_not_create_a_new_original_endpoint509 rows s read.lower,
        output_rows_do_not_create_a_new_original_endpoint509 rows s read.upper,
        read.orderedLower,read.orderedUpper⟩,
      named,old,sameKey.trans keyed,Eq.mp sameInput inputs⟩
  · rintro ⟨safe,key,tree,verdict,writes,read,named,use,keyed,inputs⟩
    exact ⟨safe,key,tree,verdict,writes.trans ordered.symm,full_write_membership_after_appending509 t,
      adding_typed_outputs_keeps_the_original_residual_reads509 rows read,named,
      appendActualUse509 rows use,keyed,inputs⟩

private theorem moved_frame_same_site509 {p : FullProblem} {d : Dictionary}
    {a : OriginalResidualSite508 p} (t : OriginalSelectedTree508 p p.old.root d)
    (rows : List (RetainedEquation p.state.base)) (same : t.frame = a.frame) :
    (moveSelectedTree509 rows t).frame = (appendValueSite509 rows a).frame :=
  (moved_tree_does_not_change_the_original_selected_frame509 rows t).trans same

/-- Checks which physical writes would make this explicit report valid,
and returns precisely those writes. It does not edit the snapshot. -/
def proposePreparedWrites509 {p : FullProblem} {d : Dictionary}
    (s : SourceLedger502 p) (a : OriginalResidualSite508 p)
    (t : OriginalSelectedTree508 p p.old.root d) (same : t.frame = a.frame)
    (k : G07Key508) (lo hi : EndpointShape508) (u : G07UseKey508) (r : Checker408.Result)
    (w : PreparedSelectedWire509) : Option (List (RetainedEquation p.state.base)) :=
  let rows := originalTreeRows509 t
  if checkPreparedSelected509 (appendSourceLedger509 rows s) (appendValueSite509 rows a)
      (moveSelectedTree509 rows t) (moved_frame_same_site509 t rows same) k lo hi u r w
    then some rows else none

theorem proposed_rows_can_be_read_exactly_for_the_independent_prepared_report509
    {p : FullProblem} {d : Dictionary}
    (s : SourceLedger502 p) (a : OriginalResidualSite508 p)
    (t : OriginalSelectedTree508 p p.old.root d) (same : t.frame = a.frame)
    (k : G07Key508) (lo hi : EndpointShape508) (u : G07UseKey508) (r : Checker408.Result) :
    (∃ w, proposePreparedWrites509 s a t same k lo hi u r w = some (originalTreeRows509 t)) ↔
      OriginalPreparedProposal509 s a t k lo hi u r := by
  let rows := originalTreeRows509 t
  have fixed := expecting_the_same_prepared_proposal_after_its_exact_writes509 s a t k lo hi u r
  have checked := prepared_selected_checker_is_exact_for_the_given_original_candidate_tree509
    (p := appendExactRows509 p rows) (appendSourceLedger509 rows s) (appendValueSite509 rows a)
    (moveSelectedTree509 rows t) (moved_frame_same_site509 t rows same) k lo hi u r
  refine Iff.trans ?_ (checked.trans fixed)
  constructor
  · rintro ⟨w,ran⟩
    exact ⟨w,by
      dsimp only [proposePreparedWrites509] at ran
      split at ran
      · assumption
      · contradiction⟩
  · rintro ⟨w,ran⟩
    exact ⟨w,by have before := ran; dsimp [rows] at before; simp [proposePreparedWrites509,before]⟩

theorem successful_prepared_write_proposal_is_exact_and_sound_only_after_application509
    {p : FullProblem} {d : Dictionary} (s : SourceLedger502 p) (a : OriginalResidualSite508 p)
    (t : OriginalSelectedTree508 p p.old.root d) (same : t.frame = a.frame)
    (k : G07Key508) (lo hi : EndpointShape508) (u : G07UseKey508) (r : Checker408.Result)
    (w : PreparedSelectedWire509) (rows : List (RetainedEquation p.state.base))
    (ran : proposePreparedWrites509 s a t same k lo hi u r w = some rows) :
    rows = originalTreeRows509 t ∧ rows.map decodeRowWrite509 = r.writes ∧
    ∀ m, FitsFull (appendExactRows509 p rows).state m →
      ExactResidualEvidence508 (appendExactRows509 p rows) (appendSourceLedger509 rows s)
        m (.selected k lo hi u r) := by
  dsimp only [proposePreparedWrites509] at ran
  split at ran
  · rename_i accepted
    have exactRows := Option.some.inj ran
    subst rows
    have old := (proposed_rows_can_be_read_exactly_for_the_independent_prepared_report509 s a t same k lo hi u r).mp
      ⟨w,by simp [proposePreparedWrites509,accepted]⟩
    exact ⟨rfl,(physical_tree_rows_reencode_the_exact_preorder_writes509 t).trans old.2.2.2.2.1.symm,
      fun m fit => prepared_selected_checker_has_original_meaning_in_every_fit_of_the_same_state509
        (appendSourceLedger509 (originalTreeRows509 t) s) (appendValueSite509 (originalTreeRows509 t) a)
        (moveSelectedTree509 (originalTreeRows509 t) t) (moved_frame_same_site509 t _ same)
        k lo hi u r w accepted m fit⟩
  · contradiction

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
