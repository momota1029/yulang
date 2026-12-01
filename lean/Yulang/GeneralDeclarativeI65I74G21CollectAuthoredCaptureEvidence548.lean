import Yulang.GeneralDeclarativeI65I74G21CapturedPairLocalEvidence548

namespace Yulang.G21OriginalKind535.FixedEffect545

def collectLocalCaptureEvidence {seed : AuthoredAssignment541}
    (offer : (k : CapturedArrow) → Option (LocalCaptureEvidence seed k)) :
    List CapturedArrow → Option (List (CertifiedLocalCapture seed))
  | [] => some []
  | k::rest => do
    let proof ← offer k
    let tail ← collectLocalCaptureEvidence offer rest
    pure (⟨k,proof⟩ :: tail)

theorem collecting_effect_evidence_preserves_every_written_capture_in_its_existing_order
    {seed : AuthoredAssignment541} (offer : (k : CapturedArrow) → Option (LocalCaptureEvidence seed k))
    (ks : List CapturedArrow) (entries : List (CertifiedLocalCapture seed))
    (got : collectLocalCaptureEvidence offer ks = some entries) :
    entries.map Sigma.fst = ks := by
  induction ks generalizing entries with
  | nil => cases Option.some.inj got; rfl
  | cons k tail ih =>
    unfold collectLocalCaptureEvidence at got
    obtain ⟨e,_,next⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨rest,built,done⟩ := Option.bind_eq_some_iff.mp next
    cases Option.some.inj done
    simp only [List.map_cons,ih _ built]

theorem all_written_pairs_can_be_collected_exactly_when_each_has_support_evidence
    {seed : AuthoredAssignment541} (offer : (k : CapturedArrow) → Option (LocalCaptureEvidence seed k))
    (ks : List CapturedArrow) :
    (∃ entries, collectLocalCaptureEvidence offer ks = some entries) ↔
      ∀ k ∈ ks, ∃ proof, offer k = some proof := by
  induction ks with
  | nil => simp [collectLocalCaptureEvidence]
  | cons k tail ih =>
    constructor
    · rintro ⟨entries,built⟩ p hp
      unfold collectLocalCaptureEvidence at built
      obtain ⟨c,checked,next⟩ := Option.bind_eq_some_iff.mp built
      obtain ⟨rest,rec,done⟩ := Option.bind_eq_some_iff.mp next
      rcases List.mem_cons.mp hp with rfl|seen
      · exact ⟨c,checked⟩
      · exact ih.mp ⟨rest,rec⟩ p seen
    · intro ready
      obtain ⟨kProof,isK⟩ := ready k (List.Mem.head _)
      obtain ⟨rest,got⟩ := ih.mpr (fun p hp => ready p (List.Mem.tail _ hp))
      exact ⟨⟨k,kProof⟩::rest,by simp [collectLocalCaptureEvidence,isK,got]⟩

theorem the_evidence_collector_supplies_a_common_finite_effect_table_for_the_original_capture_list
    {seed : AuthoredAssignment541} (offer : (k : CapturedArrow) → Option (LocalCaptureEvidence seed k))
    (ks : List CapturedArrow) (entries : List (CertifiedLocalCapture seed))
    (got : collectLocalCaptureEvidence offer ks = some entries) :
    knownCapturedEffects seed (supportRows (packedLocalSupportTable entries)) 0 ks := by
  have raw := assembling_certified_local_pairs_yields_all_actual_fixed_effect_facts seed entries
  rw [collecting_effect_evidence_preserves_every_written_capture_in_its_existing_order offer ks entries got] at raw
  exact raw

end Yulang.G21OriginalKind535.FixedEffect545
