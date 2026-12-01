import Yulang.GeneralDeclarativeI65I74G20ActualCandidate534

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace Yulang.G20OriginalEnd534.ActualRawThree
open GeneralDeclarativeI65
open GeneralDeclarativeI65.I72 (Event SourceTrace SourcePrimitives RootCycle)
open GeneralDeclarativeI65.I72.Checker408 (Result)
open GeneralDeclarativeI65.I72

def fullState : I72.State := ⟨s,⟨fun _ _ _ _ => none⟩⟩

/-- This actual example is closed and has no needs, no where children,
and no named outputs. The gate is not a new total classifier. -/
def actualLocal : SourcePrimitives where
  elected := fun ss q e needs => ss.core = ActualRawThree.s ∧ q = root ∧
    e.frame.decl = decl ∧ needs = [] ∧ e.frame.input 8 = gap
  other := fun _ _ _ _ => False

def actualReport : Result := Check408.nullaryReport decl

private theorem actual_pick_is_the_only_original_candidate (origin : SelectedHeadOrigin395 actualOldTape) :
    origin.pick = originalCandidate := by
  have once : ∀ ds (same : ds = [decl]),
      let t : CandidateTape s root ds := same.symm ▸ .next (.matched originalCandidate) .nil
      storedCandidateEntries401 t = [(0,⟨decl,originalCandidate⟩)] := by
    intro ds same
    cases same
    rfl
  have seen := original_stored_entry_is_listed401 origin.stored
  change (origin.visibleOrdinal,⟨decl,origin.pick⟩) ∈ storedCandidateEntries401 actualOldTape at seen
  unfold actualOldTape at seen
  rw [once _ exact_only_visible] at seen
  exact eq_of_heq (Sigma.mk.inj (congrArg Prod.snd (List.mem_singleton.mp seen))).2

theorem actual_three_level_report_has_an_original_selected_trace534 :
    ∃ e : Event fullState root,
      Nonempty (SourceTrace actualLocal fullState root actualReport.tree (some e)) ∧
      e.frame.input 8 = gap ∧
      Check408.encodedEventWrites e = [] ∧ e.kids = [] := by
  obtain ⟨origin⟩ := selected_head_original_origin395
    the_original_three_level_authored_declaration_is_in_the_complete_old_tape
  have h := actual_pick_is_the_only_original_candidate origin
  let e : Event fullState root := ⟨preoutputFrameOfOrigin399 origin unusedPlacement403
    (fun _ => emptyCapture403),origin.pick.head,fun i => Fin.elim0 i⟩
  have input : e.frame.input 8 = gap := by
    change preoutputInputOfHead399 origin.pick.head (fun _ => emptyCapture403) 8 = gap
    rw [h]
    rfl
  have eDecl : e.frame.decl = decl := rfl
  have kids : e.kids = [] := by
    simp [Event.kids,frameWhereKids400,AuthoredBodyFrame393.clauses,children,eDecl,decl]
  have actual : SourceTrace actualLocal fullState root actualReport.tree (some e) :=
    .selected e no_old_root_cycle_on_the_actual_lower_demand
      ⟨rfl,rfl,rfl,rfl,input⟩ .nil (kids ▸ .nil)
  have writes : Check408.encodedEventWrites e = [] :=
    List.length_eq_zero_iff.mp (by simp [Check408.encodedEventWrites,root])
  exact ⟨e,⟨actual⟩,input,writes,kids⟩

/-- Data-only validation of the positive no-write report for this
particular original fixture. False means only that this witness did
not authenticate that report; it is not a language verdict. -/
def scopedReportCheck (ends : EndpointTape) (crosses : CrossingRows) (presented : Result) : Bool :=
  acceptsEndpoints s root decl ends &&
    checkCrossingRows s 31 32 33 34 crosses &&
    Check408.matchesNoWrites presented actualReport.tree actualReport.verdict

theorem scoped_report_checks_the_original_three_level_positive_case534 :
    scopedReportCheck ⟨990,0,0,1⟩ ⟨0,1,2,3⟩ actualReport = true ∧
      scopedReportCheck ⟨990,0,1,0⟩ ⟨0,1,2,3⟩ actualReport = false ∧
      scopedReportCheck ⟨990,0,0,1⟩ ⟨0,14,2,3⟩ actualReport = false ∧
      scopedReportCheck ⟨990,0,0,1⟩ ⟨0,1,14,3⟩ actualReport = false ∧
      scopedReportCheck ⟨990,0,0,1⟩ ⟨0,1,2,3⟩ {actualReport with tree := .ambiguous} = false :=
  by decide +kernel

theorem checked_scoped_report_replays_original_election_and_preserves_exact_shape534
    {ends crosses presented} (ok : scopedReportCheck ends crosses presented = true) :
    presented.verdict = actualReport.verdict ∧ presented.writes = [] ∧
      ∃ e : Event fullState root,
        Nonempty (SourceTrace actualLocal fullState root presented.tree (some e)) ∧
        e.frame.input 8 = gap ∧ Check408.encodedEventWrites e = [] := by
  obtain ⟨shape,verdict,writes⟩ := Check408.matchesNoWrites_exact408.mp (Bool.and_eq_true_iff.mp ok).2
  obtain ⟨e,trace,input,eventWrites,_⟩ := actual_three_level_report_has_an_original_selected_trace534
  exact ⟨verdict,writes,e,shape.symm ▸ trace,input,eventWrites⟩

end Yulang.G20OriginalEnd534.ActualRawThree
