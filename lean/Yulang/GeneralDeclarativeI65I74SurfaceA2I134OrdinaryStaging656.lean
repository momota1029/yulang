import Yulang.GeneralDeclarativeI65I74SurfaceA2I134OffsetTape656

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655
open C653 C654 I125Upper643

def stagedOrdinaryView656 (o : OriginalObservation654) : FinalView655 :=
  ⟨.prior ⟨⟨.role o,none,none⟩,none⟩,none⟩

/-- An independently written ordinary observation enters the existing
final ordinary branch without passing through the upper producer slot or
the delayed extension. This also allows non-selected and diagnostic views. -/
theorem original_ordinary_observation_lifts656 {files : List OriginalFile} {q : OriginalOccurrence}
    {f : Frontier655} {o : OriginalObservation654}
    (front : FrontierWritten655 files q f) (ordinary : upperEnvelopeMarker f.parts.receiver = false)
    (write : OriginalObservationWritten files q o) :
    runFinalView655 files q = some (stagedOrdinaryView656 o) := by
  have fr := (frontier_exact655 _ _ _).mpr front
  have pr := (priority_exact655 _ _ (.role o)).mpr ⟨f,front,ordinary,write⟩
  have retained : runRetainedPriority655 files q = some ⟨.role o,none,none⟩ := by
    simp [runRetainedPriority655,pr,fr,retainUpperRelease655]
  have existsAttested : runAttestedPriority655 files q = some ⟨⟨.role o,none,none⟩,none⟩ := by
    simp [runAttestedPriority655,retained,attachProducerTokens655]
  have established := prior_attestation_preserved655 existsAttested
  simp [stagedOrdinaryView656,runFinalView655,established]

theorem staged_ordinary_observation_exact656 {files : List OriginalFile} {q : OriginalOccurrence}
    {o : OriginalObservation654} :
    runFinalView655 files q = some (stagedOrdinaryView656 o) ↔
      OriginalOrdinaryFront655 files q ∧ OriginalObservationWritten files q o := by
  constructor
  · intro checked
    have prior : AttestedPriorityWritten655 files q ⟨⟨.role o,none,none⟩,none⟩ :=
      ((final_view_exact655 _ _ _).mp checked).1
    obtain ⟨f,front,typed,_⟩ := prior.1
    exact ⟨⟨f,front,typed.1⟩,typed.2⟩
  · rintro ⟨⟨f,front,ordinary⟩,o⟩
    exact original_ordinary_observation_lifts656 front ordinary o

/-- At any authored typed election, the old release token evidence
survives alongside the exact optional dictionary, not instead of it. -/
theorem original_typed_ordinary_lifts656 {files : List OriginalFile} {q : OriginalOccurrence}
    {f : Frontier655} {p : ScopedTypedWhere654}
    (front : FrontierWritten655 files q f) (ordinary : upperEnvelopeMarker f.parts.receiver = false)
    (written : TypedElectionWritten files q p) :
    ∃ t, ReleaseTokensWritten files p.prelude t ∧
      runFinalView655 files q =
        some (stagedOrdinaryView656 ⟨⟨.elected p,readReadyDictionary files q p⟩,some t⟩) := by
  obtain ⟨t,_,bytes⟩ := original_release_tokens_total written.2.2.2.1
  let o : OriginalObservation654 := ⟨⟨.elected p,readReadyDictionary files q p⟩,some t⟩
  have dictionary := (optional_ready_dictionary_exact files q p (readReadyDictionary files q p)).mp rfl
  have witness : OriginalObservationWritten files q o :=
    ⟨⟨written,dictionary⟩,⟨t,rfl,bytes⟩⟩
  exact ⟨t,bytes,original_ordinary_observation_lifts656 front ordinary witness⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655
