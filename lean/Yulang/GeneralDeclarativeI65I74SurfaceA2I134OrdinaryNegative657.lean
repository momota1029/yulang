import Yulang.GeneralDeclarativeI65I74SurfaceA2I134OrdinaryStaging656

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

open C653 C654 I125Upper643

/-- The output of a clean but non-selected ordinary occurrence contains no
dictionary. This is determined by the decision, not by a failing dictionary
lookup, and does not depend on the file payload. -/
theorem nonselected_ready_none657 (files : List OriginalFile) (q : OriginalOccurrence)
    (p : ScopedTypedWhere654) (notKept : ∀ h, p.decision ≠ .kept h) :
    readReadyDictionary files q p = none := by
  cases hd : p.decision with
  | kept h => exact False.elim (notKept h hd)
  | noMatch | ambiguous | rejectedK2 =>
    simp [readReadyDictionary,readGroundDictionary,readNominalDictionary,hd]

/-- The earlier release of an independently established ordinary judgment
is retained even if there is no selected head, and neither form of
ready dictionary can be returned at that occurrence. -/
theorem original_nonselected_ordinary_lifts657
    {files : List OriginalFile} {q : OriginalOccurrence}
    {f : Frontier655} {p : ScopedTypedWhere654}
    (front : FrontierWritten655 files q f)
    (ordinary : upperEnvelopeMarker f.parts.receiver = false)
    (typed : TypedElectionWritten files q p) (notKept : ∀ h, p.decision ≠ .kept h) :
    ∃ t, ReleaseTokensWritten files p.prelude t ∧
      runFinalView655 files q = some (stagedOrdinaryView656 ⟨⟨.elected p,none⟩,some t⟩) := by
  simpa only [nonselected_ready_none657 files q p notKept] using
    original_typed_ordinary_lifts656 front ordinary typed

/-- Any loaded rows can remain in the original scope; when their visible
projection is empty, a non-inspecting receiver has no selected row. -/
theorem hidden_rows_no_match657 {p : WhereInput654}
    (root : rootInspection p.receiver = false)
    (empty : p.visible = []) :
    WhereElectionWritten p.receiver p.visible .noMatch := by
  apply (where_election_exact _ _ _).mp
  simp [whereElection, empty, plainElection, root]

/-- These are two successful physical candidates, not deduplicated names.
Their reversal therefore cannot remove ambiguity. The absent where inputs
and the two non-strict written visits exclude a K2 override in this fragment. -/
theorem two_capturing_rows_ambiguous657 {v : Shape} {a b : HeadRead}
    (root : rootInspection v = false)
    (av : WrittenVisit a.head.first v .captureOrMatch)
    (bv : WrittenVisit b.head.first v .captureOrMatch) :
    WhereElectionWritten v [(a,[]),(b,[])] .ambiguous ∧
      WhereElectionWritten v [(b,[]),(a,[])] .ambiguous := by
  have ha := written_visit_exact av
  have hb := written_visit_exact bv
  constructor <;> apply (where_election_exact _ _ _).mp <;>
    simp [whereElection,seenWhereCycle,plainElection,root,firstStrict,strictTest,firstMatch,ha,hb]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655
