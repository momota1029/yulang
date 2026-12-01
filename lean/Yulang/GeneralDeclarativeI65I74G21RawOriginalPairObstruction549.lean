import Yulang.GeneralDeclarativeI65I74G21OneKnownHeadAndFiniteRows549

/-! A genuine mismatch of one readable original pair doesn't require all
unrelated original visible cells to be parsable or pairable. -/
namespace Yulang.G21OriginalKind535.FixedEffect545
open GeneralDeclarativeI65 (State Model)
open GeneralDeclarativeWitnessDeclaredState357 (AuthoredNominal)

def rawOriginalPairHasKnownMismatch (decls : OlderBindingDeclarations)
    (oldRead newRead : Nat → Option GroundPayloadCode) (a b : AuthoredNominal) : Bool :=
  match readCapturedView [a,b] with
  | none => false
  | some pr =>
    oneKnownEndpointMismatch .input decls oldRead newRead pr.arrow ||
    oneKnownEndpointMismatch .output decls oldRead newRead pr.arrow

def checkAnyWrittenOldArrowObstruction (s : State) (seed : Model) (old : AuthoredAssignment541)
    (decls : OlderBindingDeclarations) (od nd : Nat) : Bool :=
  let oldRead := finiteCodesFromActualValues od old
  let newRead := finiteCodesFromActualValues nd seed.assignment
  s.current.visible.any (fun a => s.current.visible.any (rawOriginalPairHasKnownMismatch decls oldRead newRead a))

theorem one_real_raw_original_pair_is_sufficient_even_if_other_visible_pairs_cannot_be_recovered
    (s : State) (seed : Model) (old : AuthoredAssignment541) (decls : OlderBindingDeclarations)
    (prov : OlderBindingProvenance decls old seed.assignment) (od nd : Nat)
    (bad : checkAnyWrittenOldArrowObstruction s seed old decls od nd = true) :
    ¬ ∃ m, ScopedFit s seed m := by
  unfold checkAnyWrittenOldArrowObstruction at bad
  obtain ⟨a,ha,hit⟩ := List.any_eq_true.mp bad
  obtain ⟨b,hb,pairHit⟩ := List.any_eq_true.mp hit
  unfold rawOriginalPairHasKnownMismatch at pairHit
  split at pairHit
  next => cases pairHit
  next p _ =>
    let oldRead := finiteCodesFromActualValues od old
    let newRead := finiteCodesFromActualValues nd seed.assignment
    have full := p.exactlyWritten
    change [a,b] = [p.arrow.before,p.arrow.after] at full
    have h₁ := (List.cons.inj full).1
    have h₂ := (List.cons.inj (List.cons.inj full).2).1
    have left : p.arrow.before ∈ s.current.visible := h₁ ▸ ha
    have right : p.arrow.after ∈ s.current.visible := h₂ ▸ hb
    have anySide (side : KnownEndpointSide)
        (free : valueHasNoWrittenRowVariables543 (side.written p.arrow) = true)
        (clash : oneKnownEndpointMismatch side decls oldRead newRead p.arrow = true) :=
      one_known_original_endpoint_mismatch_is_sound_without_the_other_endpoint_or_rows s seed old decls oldRead newRead
        prov (finite_codes_read_directly_from_old_values_always_certify_the_original_value_frame od old)
        (finite_codes_read_directly_from_old_values_always_certify_the_original_value_frame nd seed.assignment)
        side p.arrow left right free clash
    have casesBoth : oneKnownEndpointMismatch .input decls oldRead newRead p.arrow = true ∨
        oneKnownEndpointMismatch .output decls oldRead newRead p.arrow = true := by
      simpa only [Bool.or_eq_true] using pairHit
    rcases casesBoth with h|h
    · exact anySide .input p.independentInput h
    · exact anySide .output p.independentOutput h

def answerFromRawKnownPairOrFiniteRows (s : State) (seed : Model)
    (decls : OlderBindingDeclarations) (old : AuthoredAssignment541)
    (oldRows : Nat → Option ResolvedEffectTree)
    (prov : OlderBindingProvenance decls old seed.assignment)
    (rowOK : OlderResolvedRowFrame oldRows old) (od nd d : Nat) (q : SourceQuery) : Option Answer :=
  if checkAnyWrittenOldArrowObstruction s seed old decls od nd then some .noModel
  else answerOlderOriginWithoutPayloadTables s seed decls old oldRows prov rowOK od nd d q

theorem a_positive_raw_pair_screen_is_an_exact_refusal_in_the_original_model_problem
    (s : State) (seed : Model) (decls : OlderBindingDeclarations) (old : AuthoredAssignment541)
    (rows : Nat → Option ResolvedEffectTree) (prov : OlderBindingProvenance decls old seed.assignment)
    (rowOK : OlderResolvedRowFrame rows old) (od nd d : Nat) (q : SourceQuery)
    (hit : checkAnyWrittenOldArrowObstruction s seed old decls od nd = true) :
    HasExactOriginalAnswer s seed q (answerFromRawKnownPairOrFiniteRows s seed decls old rows prov rowOK od nd d q) := by
  have noFit := one_real_raw_original_pair_is_sufficient_even_if_other_visible_pairs_cannot_be_recovered s seed old decls prov od nd hit
  have vacuous : ∀ m : Model, ScopedFit s seed m → sourceQueryHolds q m :=
    fun m fit => False.elim (noFit ⟨m,fit⟩)
  simp [HasExactOriginalAnswer,answerFromRawKnownPairOrFiniteRows,hit,noFit]
  exact vacuous

end Yulang.G21OriginalKind535.FixedEffect545
