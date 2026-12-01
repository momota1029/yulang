import Yulang.GeneralDeclarativeI65I74G21ResolvedBindingEvidence549

namespace Yulang.G21OriginalKind535.FixedEffect545

theorem offering_resolved_syntax_yields_evidence_exactly_for_the_matching_closed_binding
    (lookup : Nat → Option ResolvedArrowBinding) (payloads : Nat → Option GroundPayloadCode)
    {seed : AuthoredAssignment541} (bOK : ResolvedBindingFrame lookup seed)
    (pOK : groundedValueFrame payloads seed) (k : CapturedArrow) :
    (∃ e, offerResolvedArrowBinding lookup payloads bOK pOK k = some e) ↔
    ∃ b, lookup k.valueName = some b ∧ MatchesResolvedBinding payloads b k := by

  unfold offerResolvedArrowBinding
  split
  next eq => simp [eq]
  next b found =>
    have reduction :
        (∃ c, lookup k.valueName = some c ∧ MatchesResolvedBinding payloads c k) ↔
          MatchesResolvedBinding payloads b k := by
      constructor
      · rintro ⟨c,h,cert⟩
        cases Option.some.inj (found.symm.trans h)
        exact cert
      · exact fun cert => ⟨b,found,cert⟩
    rw [reduction]
    split
    next hi =>
      split
      next ho =>
        split
        next miss =>
          constructor
          · rintro ⟨e,h⟩; cases h
          · intro h
            obtain ⟨ins,ri⟩ := (closed_occurrence_syntax_is_readable_exactly_when_all_leaves_are_resolved _).mpr h.inputClosed
            rw [miss] at ri; cases ri
        next ins ri =>
          split
          next miss =>
            constructor
            · rintro ⟨e,h⟩; cases h
            · intro h
              obtain ⟨outs,ro⟩ := (closed_occurrence_syntax_is_readable_exactly_when_all_leaves_are_resolved _).mpr h.outputClosed
              rw [miss] at ro; cases ro
          next outs ro =>
            exact ⟨fun _ => ⟨hi,ho,
              (closed_occurrence_syntax_is_readable_exactly_when_all_leaves_are_resolved _).mp ⟨ins,ri⟩,
              (closed_occurrence_syntax_is_readable_exactly_when_all_leaves_are_resolved _).mp ⟨outs,ro⟩⟩,
              fun _ => ⟨_,rfl⟩⟩
      next no =>
        constructor
        · rintro ⟨e,h⟩; cases h
        · intro h; exact False.elim (no h.readOutput)
    next no =>
      constructor
      · rintro ⟨e,h⟩; cases h
      · intro h; exact False.elim (no h.readInput)

theorem unresolvable_effects_never_issue_an_empty_default_certificate
    (lookup : Nat → Option ResolvedArrowBinding) (payloads : Nat → Option GroundPayloadCode)
    {seed : AuthoredAssignment541} (bOK : ResolvedBindingFrame lookup seed)
    (pOK : groundedValueFrame payloads seed) (k : CapturedArrow) (b : ResolvedArrowBinding)
    (found : lookup k.valueName = some b)
    (unsupported : ¬ AllOccurrencesResolved b.incoming ∨ ¬ AllOccurrencesResolved b.outgoing) :
    offerResolvedArrowBinding lookup payloads bOK pOK k = none := by
  cases h : offerResolvedArrowBinding lookup payloads bOK pOK k with
  | none => rfl
  | some e =>
    obtain ⟨c,hc,cert⟩ :=
      (offering_resolved_syntax_yields_evidence_exactly_for_the_matching_closed_binding lookup payloads bOK pOK k).mp ⟨e,h⟩
    have same : b = c := Option.some.inj (found.symm.trans hc)
    cases same
    exact False.elim (unsupported.elim (fun n => n cert.inputClosed) (fun n => n cert.outputClosed))

end Yulang.G21OriginalKind535.FixedEffect545
