import Yulang.GeneralDeclarativeI65I74SignedAuthorityPrefilter560

namespace Yulang.GeneralDeclarativeI65.I72.Producer479
open RetainedFull445 (FullProblem)
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)
open InputCoordinates475 (SamePhaseInputObservation478)

def SignedOriginMeaning560 (p : FullProblem) (gd : CheckedTable p.old.state.core.current)
    {n : Nat} (pos : Positions n) (rel : List (Fin n × Fin n)) (basis : PriorPhase)
    (report : SamePhaseInputObservation478) (wire : InputInspectionWire n) : Prop :=
  ∃ event : TypedInput p gd pos rel, basis.ExactFor event ∧
    IssueIsFaithful basis event wire ∧ report = event.report

theorem signed_entry_is_exact_roots_and_independent_origin560
    (p : FullProblem) (gd : CheckedTable p.old.state.core.current)
    {n : Nat} (pos : Positions n) (rel : List (Fin n × Fin n)) (basis : PriorPhase)
    (report : SamePhaseInputObservation478) (wire : InputInspectionWire n × List (Fin n)) :
    SignedEntryMeaning560 p gd pos rel basis report wire ↔
      SignedRootGuard560 p pos rel wire.2 ∧ SignedOriginMeaning560 p gd pos rel basis report wire.1 := by
  constructor
  · rintro ⟨event, prior, issue, roots, same⟩
    exact ⟨roots, event, prior, issue, same⟩
  · rintro ⟨roots, event, prior, issue, same⟩
    exact ⟨event, prior, issue, roots, same⟩

abbrev SignedContinuation560 :=
  (n : Nat) → Positions n → List (Fin n × Fin n) → PriorPhase →
    SamePhaseInputObservation478 → InputInspectionWire n → Bool

/-- Only cases surviving the executable filters need independent origin
reflection. The continuation sees the original signed data and the same prior. -/
def SignedContinuationExactOnSurvivors560 (p : FullProblem)
    (gd : CheckedTable p.old.state.core.current) (verify : SignedContinuation560) : Prop :=
  ∀ n pos rel basis report (wire : InputInspectionWire n × List (Fin n)),
    signedEntryDataPrefilter560 p gd pos rel basis report wire = true →
    (verify n pos rel basis report wire.1 = true ↔
      SignedOriginMeaning560 p gd pos rel basis report wire.1)

/-- Executable dispatch once a concrete signed continuation is supplied.
A false prefilter does not invoke the continuation. -/
def stagedEntry560 (p : FullProblem) (gd : CheckedTable p.old.state.core.current)
    (verify : SignedContinuation560) (n : Nat) (pos : Positions n)
    (rel : List (Fin n × Fin n)) (basis : PriorPhase) :
    Sum Flat481.FlatReport SamePhaseInputObservation478 →
    Sum Flat481.FlatWitness (InputInspectionWire n × List (Fin n)) → Bool
  | .inl report, .inl wire => Flat481.check_full_flat p report wire
  | .inl _, .inr _ => false
  | .inr _, .inl _ => false
  | .inr report, .inr wire =>
      if signedEntryDataPrefilter560 p gd pos rel basis report wire
      then verify n pos rel basis report wire.1
      else false

theorem staged_signed_entry_reflects_the_original_on_an_exact_continuation560
    (p : FullProblem) (gd : CheckedTable p.old.state.core.current)
    (verify : SignedContinuation560) (exactOn : SignedContinuationExactOnSurvivors560 p gd verify)
    (n : Nat) (pos : Positions n) (rel : List (Fin n × Fin n)) (basis : PriorPhase)
    (report : SamePhaseInputObservation478) (wire : InputInspectionWire n × List (Fin n)) :
    stagedEntry560 p gd verify n pos rel basis (.inr report) (.inr wire) = true ↔
      SignedEntryMeaning560 p gd pos rel basis report wire := by
  constructor
  · intro ran
    by_cases surviving : signedEntryDataPrefilter560 p gd pos rel basis report wire = true
    · have verified : verify n pos rel basis report wire.1 = true := by
        simpa [stagedEntry560, surviving] using ran
      have roots :=
        (request_signed_root_indices_exact560 p pos rel wire.2).mp
          (Bool.and_eq_true_iff.mp surviving).1
      exact (signed_entry_is_exact_roots_and_independent_origin560 ..).mpr
        ⟨roots, (exactOn n pos rel basis report wire surviving).mp verified⟩
    · simp [stagedEntry560, surviving] at ran
  · intro meaning
    have surviving := exact_signed_input_passes_the_full_data_prefilter560 meaning
    have origin := ((signed_entry_is_exact_roots_and_independent_origin560 ..).mp meaning).2
    have verified := (exactOn n pos rel basis report wire surviving).mpr origin
    simp [stagedEntry560, surviving, verified]

theorem staged_entry_matches_the_frozen_witness_on_all_inputs560
    (p : FullProblem) (gd : CheckedTable p.old.state.core.current)
    (verify : SignedContinuation560) (exactOn : SignedContinuationExactOnSurvivors560 p gd verify)
    (n : Nat) (pos : Positions n) (rel : List (Fin n × Fin n)) (basis : PriorPhase)
    (report : Sum Flat481.FlatReport SamePhaseInputObservation478)
    (wire : Sum Flat481.FlatWitness (InputInspectionWire n × List (Fin n))) :
    stagedEntry560 p gd verify n pos rel basis report wire =
      entryExistenceWitness560 p gd n pos rel basis report wire := by
  cases report <;> cases wire
  · rfl
  · rfl
  · rfl
  · exact Bool.eq_iff_iff.mpr
      ((staged_signed_entry_reflects_the_original_on_an_exact_continuation560
        p gd verify exactOn n pos rel basis ..).trans
          (signed_entry_existence_witness_exact560 p gd n pos rel basis ..).symm)

theorem qualified_event_has_an_accepted_wire_at_the_staged_entry560
    (verify : SignedContinuation560) {n : Nat}
    {p : FullProblem} {gd : CheckedTable p.old.state.core.current}
    (exactOn : SignedContinuationExactOnSurvivors560 p gd verify)
    {pos : Positions n} {rel : List (Fin n × Fin n)} {basis : PriorPhase}
    (event : TypedInput p gd pos rel) (prior : basis.ExactFor event)
    (roots : List (Fin n)) (rootsOk : SignedRootGuard560 p pos rel roots) :
    ∃ wire : InputInspectionWire n, IssueIsFaithful basis event wire ∧
      stagedEntry560 p gd verify n pos rel basis (.inr event.report) (.inr (wire, roots)) =
        true := by
  obtain ⟨wire, faithful, run⟩ :=
    an_exact_input_issues_a_finite_accepted_wire_with_the_same_roots560 event prior roots rootsOk
  exact ⟨wire, faithful,
    (staged_entry_matches_the_frozen_witness_on_all_inputs560 p gd verify exactOn
      n pos rel basis ..).trans run⟩

end Yulang.GeneralDeclarativeI65.I72.Producer479
