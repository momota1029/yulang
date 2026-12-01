import Yulang.GeneralDeclarativeI65I74G21OriginalResolvedBindingBoundary549

/-! Search only among presentations already justified by one common fixed
value frame. This is *not* duplicate source declaration resolution. -/
namespace Yulang.G21OriginalKind535.FixedEffect545

def onlyResolvedBinding (e : Nat × ResolvedArrowBinding) (n : Nat) : Option ResolvedArrowBinding :=
  if e.1 = n then some e.2 else none

theorem a_single_presentation_justifies_only_its_own_fixed_name
    (e : Nat × ResolvedArrowBinding) {seed : AuthoredAssignment541}
    (valid : (seed e.1).1 = e.2.meaning) : ResolvedBindingFrame (onlyResolvedBinding e) seed := by
  intro n b got
  unfold onlyResolvedBinding at got
  split at got
  next same =>
    cases same
    cases Option.some.inj got
    exact valid
  next => cases got

def tryCertifiedBindingPresentation (payloads : Nat → Option GroundPayloadCode)
    {seed : AuthoredAssignment541} (payloadOK : groundedValueFrame payloads seed)
    (k : CapturedArrow) (entry : Nat × ResolvedArrowBinding)
    (value : (seed entry.1).1 = entry.2.meaning) : Option (LocalCaptureEvidence seed k) :=
  offerResolvedArrowBinding (onlyResolvedBinding entry) payloads
    (a_single_presentation_justifies_only_its_own_fixed_name entry value) payloadOK k

theorem a_presentation_is_usable_exactly_when_it_matches_name_closedness_and_both_payloads
    (lookup : Nat → Option GroundPayloadCode) {seed : AuthoredAssignment541}
    (lookupOK : groundedValueFrame lookup seed) (k : CapturedArrow) (e : Nat × ResolvedArrowBinding)
    (valid : (seed e.1).1 = e.2.meaning) :
    (∃ p, tryCertifiedBindingPresentation lookup lookupOK k e valid = some p) ↔
     e.1 = k.valueName ∧ MatchesResolvedBinding lookup e.2 k := by
  rw [tryCertifiedBindingPresentation,offering_resolved_syntax_yields_evidence_exactly_for_the_matching_closed_binding]
  by_cases names : e.1 = k.valueName
  · simp [onlyResolvedBinding,names]
  · simp [onlyResolvedBinding,names]

def findCertifiedBindingPresentation (db : ResolvedBindingDatabase) (payloads : Nat → Option GroundPayloadCode)
    {seed : AuthoredAssignment541} (agree : db.AgreesWith seed)
    (payloadOK : groundedValueFrame payloads seed) (k : CapturedArrow) :
    Option (LocalCaptureEvidence seed k) :=
  db.attach.findSome? (fun e => tryCertifiedBindingPresentation payloads payloadOK k e.1 (agree _ e.2))

theorem existence_of_a_successful_finite_option_search_ignores_its_first_match_order
    {A B : Type} (f : A → Option B) (xs : List A) :
    (∃ b, xs.findSome? f = some b) ↔ ∃ a ∈ xs, ∃ b, f a = some b := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    cases head : f a with
    | none => simpa [List.findSome?,head] using ih
    | some b =>
      constructor
      · intro _; exact ⟨a,List.Mem.head _,b,head⟩
      · intro _; exact ⟨b,by simp [List.findSome?,head]⟩

theorem the_certified_search_succeeds_exactly_when_an_authentic_closed_presentation_exists
    (db : ResolvedBindingDatabase) (payloads : Nat → Option GroundPayloadCode)
    {seed : AuthoredAssignment541} (agree : db.AgreesWith seed)
    (payloadOK : groundedValueFrame payloads seed) (k : CapturedArrow) :
    (∃ proof, findCertifiedBindingPresentation db payloads agree payloadOK k = some proof) ↔
    ∃ e ∈ db, e.1 = k.valueName ∧ MatchesResolvedBinding payloads e.2 k := by
  unfold findCertifiedBindingPresentation
  rw [existence_of_a_successful_finite_option_search_ignores_its_first_match_order]
  constructor
  · rintro ⟨e,_,got⟩
    exact ⟨e.1,e.2,(a_presentation_is_usable_exactly_when_it_matches_name_closedness_and_both_payloads
      payloads payloadOK k e.1 (agree _ e.2)).mp got⟩
  · rintro ⟨e,mem,ok⟩
    let attached : {e // e ∈ db} := ⟨e,mem⟩
    exact ⟨attached,List.mem_attach _ _,
      (a_presentation_is_usable_exactly_when_it_matches_name_closedness_and_both_payloads
        payloads payloadOK k e (agree _ mem)).mpr ok⟩

theorem certification_availability_depends_on_entries_not_order_or_repetitions
    (db other : ResolvedBindingDatabase) (payloads : Nat → Option GroundPayloadCode)
    {seed : AuthoredAssignment541} (agree : db.AgreesWith seed) (agreeOther : other.AgreesWith seed)
    (payloadOK : groundedValueFrame payloads seed) (k : CapturedArrow)
    (same : ∀ e, e ∈ db ↔ e ∈ other) :
    (∃ proof, findCertifiedBindingPresentation db payloads agree payloadOK k = some proof) ↔
    (∃ proof, findCertifiedBindingPresentation other payloads agreeOther payloadOK k = some proof) := by
  rw [the_certified_search_succeeds_exactly_when_an_authentic_closed_presentation_exists,
    the_certified_search_succeeds_exactly_when_an_authentic_closed_presentation_exists]
  exact exists_congr fun e => and_congr (same e) Iff.rfl

end Yulang.G21OriginalKind535.FixedEffect545
