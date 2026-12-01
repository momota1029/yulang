import Yulang.GeneralDeclarativeI65I74G08GuardedOpenBody520
import Yulang.GeneralDeclarativeI65I74ProjectedAliasClosure496

set_option maxHeartbeats 28000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeLowerKnown321 (Knows Ready knows_mono)
open GeneralDeclarativeOrigins321 (restriction)
open GeneralDeclarativeWitnessOrigins350 (support visible_iff)
open GeneralDeclarativeWhere319 (Capture)
open OpenTail414 (checkProjectedConstructor496 check_projected_constructor_exact496)
open CandidateTape485
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)
open ResidualScope508 (ReadActualEvents509 ForestCode509)

theorem the_projected_constructor_reads_exactly_independently_backed_heads_in_the_source_ledger520
    {p : FullProblem} (s : SourceLedger502 p) (lower : Nat) :
    checkProjectedConstructor496 p.old.state.core.current.ordinary s.table lower = true ↔
      ∃ tag, Knows (restriction s.backed) lower tag := by
  obtain ⟨attached⟩ := s.tableAttached
  have rowEq (row : Equation) :
      row ∈ (restriction (support attached)).equations ↔ row ∈ (restriction s.backed).equations :=
    (visible_iff attached row).trans (s.visible row)
  rw [check_projected_constructor_exact496 attached]
  constructor
  · rintro ⟨tag,old⟩
    exact ⟨tag,knows_mono (s:=restriction (support attached)) (t:=restriction s.backed)
      rfl (fun {_} seen => (rowEq _).mp seen) old⟩
  · rintro ⟨tag,old⟩
    exact ⟨tag,knows_mono (s:=restriction s.backed) (t:=restriction (support attached))
      rfl (fun {_} seen => (rowEq _).mpr seen) old⟩

def allOriginalLowersReady520 {p : FullProblem} (s : SourceLedger502 p) : Bool :=
  p.old.root.demand.arguments.all fun arg =>
    checkProjectedConstructor496 p.old.state.core.current.ordinary s.table arg.lower

theorem checked_lower_readiness_means_every_original_lower_has_independent_known_support520
    {p : FullProblem} (s : SourceLedger502 p) :
    allOriginalLowersReady520 s = true ↔ Ready s.backed p.old.root.demand := by
  rw [allOriginalLowersReady520,List.all_eq_true]
  exact ⟨fun packed a atArg =>
    (the_projected_constructor_reads_exactly_independently_backed_heads_in_the_source_ledger520 s _).mp
      (packed a atArg),fun known a atArg =>
    (the_projected_constructor_reads_exactly_independently_backed_heads_in_the_source_ledger520 s _).mpr
      (known a atArg)⟩

/-- The local G06 clash remains a diagnostic proof even at an epoch
where a different necessary lower head is not independently available.
This adapter is the narrow election entry: it does not use the new
negative format unless all actual lower inputs are already backed. It
does not classify the withheld packet or retry any other rule. -/
def requireOriginalLowersBeforeNewRivals520 {p : FullProblem} (s : SourceLedger502 p)
    {rows : List Equation} (wire : OriginalAssessmentInput520 p rows) : OriginalAssessmentInput520 p rows :=
  fun i ord d cell =>
    match wire i ord d cell with
    | some (.inr w) => if allOriginalLowersReady520 s then some (.inr w) else none
    | other => other

theorem withholding_a_new_rival_does_not_remove_or_replace_any_original_assessment520
    {p : FullProblem} (s : SourceLedger502 p) {rows : List Equation}
    (wire : OriginalAssessmentInput520 p rows) {i ord d} (cell : OriginalRosterCell485 p i (ord,d))
    (a : ActualCandidateAssessment518 p rows ord d) (was : wire i ord d cell = some (.inl a)) :
    requireOriginalLowersBeforeNewRivals520 s wire i ord d cell = some (.inl a) := by
  simp [requireOriginalLowersBeforeNewRivals520,was]

theorem any_ready_guarded_negative_cites_an_original_same_center_wire_and_no_unknown_lower520
    {p : FullProblem} (s : SourceLedger502 p) {rows : List Equation}
    (wire : OriginalAssessmentInput520 p rows) {i ord d} (cell : OriginalRosterCell485 p i (ord,d))
    (r : GuardedOuterRival520 s i ord d) :
    readGuardedAssessment520 s (requireOriginalLowersBeforeNewRivals520 s wire) i ord d cell
        = some (.guarded r) ↔
      wire i ord d cell = some (.inr (literalOuterWire520 r)) ∧ Ready s.backed p.old.root.demand := by
  rw [only_an_explicit_accepted_packet_puts_a_guarded_negative_at_the_original_slot520,
    ← checked_lower_readiness_means_every_original_lower_has_independent_known_support520]
  cases received : wire i ord d cell with
  | none => simp [requireOriginalLowersBeforeNewRivals520,received]
  | some msg =>
    cases msg with
    | inl old => simp [requireOriginalLowersBeforeNewRivals520,received]
    | inr fresh =>
      cases ready : allOriginalLowersReady520 s <;>
        simp [requireOriginalLowersBeforeNewRivals520,received,ready]

theorem a_real_waiting_candidate_in_the_same_ledger_rules_out_ready_negative_election520
    {p : FullProblem} (s : SourceLedger502 p) (d : GeneralDeclarations.Declaration)
    (waiting : GeneralDeclarativeI65.PendingCandidate p.old.state.core p.old.root d)
    (sameSupport : ∀ row, row ∈ (restriction s.backed).equations →
      row ∈ (restriction waiting.authority).equations) :
    allOriginalLowersReady520 s = false := by
  apply Bool.eq_false_iff.mpr
  intro ready
  have all := (checked_lower_readiness_means_every_original_lower_has_independent_known_support520 s).mp ready
  obtain ⟨tag,atLower⟩ := all waiting.arg (List.mem_of_getElem? waiting.input)
  exact waiting.noIndependent _ (knows_mono (s:=restriction s.backed) (t:=restriction waiting.authority) rfl
    (fun {_} h => sameSupport _ h) atLower)

def checkReadyGuardedPlainReport520 {p : FullProblem} (s : SourceLedger502 p)
    (wire : OriginalAssessmentInput520 p (PlainSourceRows518 s)) (children : ReadActualEvents509 p)
    {n : Nat} (gd : CheckedTable p.old.state.core.current) (pos : Positions n)
    (rel : List (Fin n × Fin n)) (coords : List (Fin n)) (allow : Nat → CandidateVisitKey485 n → Bool)
    (receipt : G05SignedReceipt489 n) (report : Checker408.Result) (whereProof : ForestCode509) : Bool :=
  checkGuardedOpenPlainReport520 s (requireOriginalLowersBeforeNewRivals520 s wire)
    children gd pos rel coords allow receipt report whereProof

theorem all_independently_known_lowers_keep_every_packet_byte_and_assessment520
    {p : FullProblem} (s : SourceLedger502 p) {rows : List Equation}
    (known : Ready s.backed p.old.root.demand) (wire : OriginalAssessmentInput520 p rows) :
    requireOriginalLowersBeforeNewRivals520 s wire = wire := by
  have ready := (checked_lower_readiness_means_every_original_lower_has_independent_known_support520 s).mpr known
  funext i ord d cell
  cases received : wire i ord d cell with
  | none => simp [requireOriginalLowersBeforeNewRivals520,received]
  | some msg =>
    cases msg <;> simp [requireOriginalLowersBeforeNewRivals520,received,ready]

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
