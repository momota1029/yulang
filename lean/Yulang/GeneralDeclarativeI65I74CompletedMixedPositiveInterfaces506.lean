import Yulang.GeneralDeclarativeI65I74StreamingOriginalMixedRoster506
import Yulang.GeneralDeclarativeI65I74ScopedMixedEvidenceSeparation505

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open GeneralDeclarations (Declaration)
open RetainedFull445 (FullProblem)
open G06Scope498

/-- Exact only for the old positive rigidMatch relation at the two actual
roster indices, not a complete mixed classification or a rejection gate. -/
theorem complete_mixed_stream_is_exact_for_the_old_positive_source_verdict506
    {p : FullProblem} (s : SourceLedger502 p) (i ord : Nat) (d : Declaration) :
    (streamOriginalMixedRoster506 p i ord d).isSome = true ↔ LocalVerdict502 s i ord d .rigidMatch :=
  streamed_original_roster_is_exact_for_the_same_existing_deep_head506 p i ord d

theorem complete_mixed_positive_excludes_only_the_already_guarded_same_cell_clash506
    {p : FullProblem} (s : SourceLedger502 p) {i ord : Nat} {d : Declaration}
    (positive : (streamOriginalMixedRoster506 p i ord d).isSome = true)
    (m : I72.Model) (fit : FitsFull p.state m) (key : G06ConflictKey498)
    (idx : key.index=i) (ordinal : key.ordinal=ord) (token : List Nat) :
    readClashWithScope504 s (checkNoActualNativeByBinderEnds505 p) key token = false :=
  any_existing_g05_source_match_excludes_the_guarded_clash_in_a_full_fit505 s m fit
    ((complete_mixed_stream_is_exact_for_the_old_positive_source_verdict506 s i ord d).mp positive)
    key idx ordinal token

/-- A different entry point keeps the G06 frame's given capture verbatim.
It does not use some successful capture from existential G05 discovery. -/
def checkOriginalMixedAtGivenFrame506 {p : FullProblem} (a : G06OriginalSite498 p) : Bool :=
  (completeOriginalMixedMenu506 p.old.state.core p.old.root.demand.arguments a.frame.decl.head).any
    (checkG06OriginalMixedHeadList499 a)

theorem check_original_mixed_frame_is_exact_for_the_given_source_capture506
    {p : FullProblem} (a : G06OriginalSite498 p) :
    checkOriginalMixedAtGivenFrame506 a = true ↔ G06OriginalHeadSpan499 a := by
  unfold checkOriginalMixedAtGivenFrame506
  rw [List.any_eq_true]
  exact listed_mixed_wire_for_an_original_capture_iff_its_actual_deep_head506
    p.old.state.core a.frame.input p.old.root.demand.arguments a.frame.decl.head

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
