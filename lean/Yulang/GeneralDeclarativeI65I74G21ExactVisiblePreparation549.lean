import Yulang.GeneralDeclarativeI65I74G21CertifiedPresentationOriginalAnswers549

/-! Separate representability/reading from satisfiability: preparation being
absent is not a verdict about the quantified original model problem. -/
namespace Yulang.G21OriginalKind535.FixedEffect545
open GeneralDeclarativeI65 (State Model)

theorem local_preparation_has_no_additional_hidden_requirements_on_a_readable_original_source
    (s : State) (seed : Model)
    (offer : (k : CapturedArrow) → Option (LocalCaptureEvidence seed.assignment k)) :
    (∃ p, prepareLocalCaptureFrame s seed offer = some p) ↔
    ∃ ks cs kept, sharedBundleFrameData s = some (ks,cs,kept) ∧
      ∀ k ∈ ks, ∃ e, offer k = some e := by
  unfold prepareLocalCaptureFrame
  split
  next absent => simp [absent]
  next ks cs kept data =>
    have equivalent :
        (∃ as bs cs, sharedBundleFrameData s = some (as,bs,cs) ∧ ∀ k ∈ as, ∃ e, offer k = some e) ↔
          ∃ es, collectLocalCaptureEvidence offer ks = some es := by
      rw [all_written_pairs_can_be_collected_exactly_when_each_has_support_evidence]
      constructor
      · rintro ⟨a,b,c,h,ready⟩
        have id : ks = a := congrArg Prod.fst (Option.some.inj (data.symm.trans h))
        intro k hk
        apply ready k
        rw [← id]
        exact hk
      · exact fun ready => ⟨ks,cs,kept,data,ready⟩
    rw [equivalent]
    split
    next missing => simp [missing]
    next entries found =>
      exact ⟨fun _ => ⟨entries,found⟩,fun _ => ⟨_,rfl⟩⟩

theorem balanced_preparation_is_exactly_lossless_regrouping_then_full_local_coverage
    (s : State) (seed : Model)
    (offer : (k : CapturedArrow) → Option (LocalCaptureEvidence seed.assignment k)) :
    (∃ p, prepareBalancedLocalCapture s seed offer = some p) ↔
    ∃ views ks cs kept, recoverBalancedWrittenCaptures s.current.visible = some views ∧
      sharedBundleFrameData (withWrittenViews s views) = some (ks,cs,kept) ∧
      ∀ k ∈ ks, ∃ e, offer k = some e := by
  unfold prepareBalancedLocalCapture
  split
  next no => simp [no]
  next views ready =>
    constructor
    · rintro ⟨p,got⟩
      obtain ⟨f,localData,_⟩ := Option.map_eq_some_iff.mp got
      obtain ⟨ks,cs,kept,data,all⟩ :=
        (local_preparation_has_no_additional_hidden_requirements_on_a_readable_original_source
          (withWrittenViews s views) seed offer).mp ⟨f,localData⟩
      exact ⟨views,ks,cs,kept,ready,data,all⟩
    · rintro ⟨vs,ks,cs,kept,read,data,all⟩
      cases Option.some.inj (ready.symm.trans read)
      obtain ⟨f,got⟩ :=
        (local_preparation_has_no_additional_hidden_requirements_on_a_readable_original_source
          (withWrittenViews s views) seed offer).mpr ⟨ks,cs,kept,data,all⟩
      exact ⟨_,Option.map_eq_some_iff.mpr ⟨f,got,rfl⟩⟩

theorem certified_capture_preparation_covers_exactly_the_original_written_binders_after_regrouping
    (s : State) (seed : Model) (db : ResolvedBindingDatabase)
    (payloads : Nat → Option GroundPayloadCode)
    (agree : db.AgreesWith seed.assignment) (payloadOK : groundedValueFrame payloads seed.assignment) :
    (∃ p, prepareFromCertifiedPresentations s seed db payloads agree payloadOK = some p) ↔
    ∃ views ks cs kept, recoverBalancedWrittenCaptures s.current.visible = some views ∧
      sharedBundleFrameData (withWrittenViews s views) = some (ks,cs,kept) ∧
      ∀ k ∈ ks, ∃ e ∈ db, e.1 = k.valueName ∧ MatchesResolvedBinding payloads e.2 k := by
  unfold prepareFromCertifiedPresentations
  rw [balanced_preparation_is_exactly_lossless_regrouping_then_full_local_coverage]
  constructor
  · rintro ⟨vs,ks,cs,kept,views,data,all⟩
    exact ⟨vs,ks,cs,kept,views,data,fun k hk =>
      (the_certified_search_succeeds_exactly_when_an_authentic_closed_presentation_exists
        db payloads agree payloadOK k).mp (all k hk)⟩
  · rintro ⟨vs,ks,cs,kept,views,data,all⟩
    exact ⟨vs,ks,cs,kept,views,data,fun k hk =>
      (the_certified_search_succeeds_exactly_when_an_authentic_closed_presentation_exists
        db payloads agree payloadOK k).mpr (all k hk)⟩

end Yulang.G21OriginalKind535.FixedEffect545
