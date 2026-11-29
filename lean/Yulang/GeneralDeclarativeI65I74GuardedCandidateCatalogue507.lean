import Yulang.GeneralDeclarativeI65I74GuardedCandidateFacts507
import Yulang.GeneralDeclarativeI65I74SourceSupplyCandidateCatalogue503

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open RetainedFull445 (FullProblem)
open CandidateTape485
open GeneralDeclarations (Declaration)
open G06Scope498

/-- This classifier builds independent proof receipts, not a dispatch
decision. The unresolved tag still uses the exact legacy negative premise. -/
def checkIndependentGuardedVerdict507 {p : FullProblem} (s : SourceLedger502 p)
    (i ord : Nat) (d : Declaration) (v : G05LocalVerdict487) : Bool :=
  let found := (streamOriginalMixedRoster506 p i ord d).isSome
  match v with
  | .rigidMatch => found
  | .rigidMismatch => decide (rosterCell485 p i = some (ord,d)) && checkGuardedCandidateClash507 s i ord
  | .unresolved => decide (rosterCell485 p i = some (ord,d)) &&
      (checkIndependentSourceUnknown507 s d && (!found && !(checkUnrestrictedCandidateClash507 s i ord)))

theorem guarded_original_candidate_classifier_has_the_exact_three_local_certificates507
    {p : FullProblem} (s : SourceLedger502 p) (i ord : Nat) (d : Declaration) (v : G05LocalVerdict487) :
    checkIndependentGuardedVerdict507 s i ord d v = true ↔ GuardedLocalVerdict507 s i ord d v := by
  have matched : (streamOriginalMixedRoster506 p i ord d).isSome = true ↔
      OriginalRosterCell485 p i (ord,d) ∧ HasRigidMatch502 p d :=
    streamed_original_roster_is_exact_for_the_same_existing_deep_head506 p i ord d
  cases v with
  | rigidMatch => exact matched
  | rigidMismatch =>
    simp only [checkIndependentGuardedVerdict507,GuardedLocalVerdict507,Bool.and_eq_true,decide_eq_true_eq,
      roster_cell_reads_exactly_its_two_original_slots485,guarded_candidate_clash_search_is_exact507]
  | unresolved =>
    have noMatch : (!(streamOriginalMixedRoster506 p i ord d).isSome) = true ↔
        ¬ (OriginalRosterCell485 p i (ord,d) ∧ HasRigidMatch502 p d) := by
      cases h : (streamOriginalMixedRoster506 p i ord d).isSome <;> simp_all
    have noClash : (!(checkUnrestrictedCandidateClash507 s i ord)) = true ↔ ¬ HasCandidateClash502 s i ord := by
      have tested := unrestricted_candidate_clash_search_is_exact_for_negative_legacy_premise507 s i ord
      cases h : checkUnrestrictedCandidateClash507 s i ord <;> simp_all
    simp only [checkIndependentGuardedVerdict507,GuardedLocalVerdict507,Bool.and_eq_true,decide_eq_true_eq,
      roster_cell_reads_exactly_its_two_original_slots485,original_unresolved_unbacked_source_test_is_computable507,
      noMatch,noClash]
    exact ⟨fun ⟨seen,unknown,noOld,noMismatch⟩ => ⟨seen,unknown,fun yes => noOld ⟨seen,yes⟩,noMismatch⟩,
      fun ⟨seen,unknown,noOld,noMismatch⟩ => ⟨seen,unknown,fun yes => noOld yes.2,noMismatch⟩⟩

def guardedCandidateCatalogue507 {p : FullProblem} (s : SourceLedger502 p) : List CandidateReceipt502 :=
  chooseCandidateCatalogue503 (p := p) fun r =>
    checkIndependentGuardedVerdict507 s r.index r.ordinal r.declaration r.verdict

private theorem canonicalTokenAtRosterEntry507 {p : FullProblem} {row : CandidateReceipt502}
    (member : row ∈ sourceCandidateSuperset503 p) : row.token = localVerdictToken503 row.verdict := by
  obtain ⟨⟨i,ord,d⟩,_,known⟩ := List.mem_flatMap.mp member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at known
  rcases known with rfl|rfl|rfl <;> rfl

theorem guarded_candidate_catalogue_compiles_exactly_into_existing_G05_local_interface507
    {p : FullProblem} (s : SourceLedger502 p) :
    G05ExactLocalProtocol487 (readCandidateReceipt502 (guardedCandidateCatalogue507 s)) (GuardedLocalVerdict507 s) := by
  constructor
  · intro i ord d token v replayed
    unfold readCandidateReceipt502 at replayed
    obtain ⟨row,found,thisVerdict⟩ := Option.map_eq_some_iff.mp replayed
    have fromList := List.mem_filter.mp (List.mem_of_find?_eq_some found)
    have ident := List.find?_some found
    simp only [decide_eq_true_eq] at ident
    have meaning := (guarded_original_candidate_classifier_has_the_exact_three_local_certificates507 s
      row.index row.ordinal row.declaration row.verdict).mp fromList.2
    rcases ident with ⟨ix,order,decl,_⟩
    simpa only [ix,order,decl,thisVerdict] using meaning
  · intro i ord d verdict meaning
    let row := sourceCandidateWire503 i ord d verdict
    let rows := guardedCandidateCatalogue507 s
    let matchRow : CandidateReceipt502 → Bool := fun r =>
      decide (r.index = i ∧ r.ordinal = ord ∧ r.declaration = d ∧ r.token = localVerdictToken503 verdict)
    have inCatalogue : row ∈ sourceCandidateSuperset503 p := by
      refine List.mem_flatMap.mpr ⟨(i,ord,d),(original_roster_cell_is_exactly_a_catalogue_entry503 ..).mpr meaning.1,?_⟩
      cases verdict <;> simp [row]
    have selected : row ∈ rows :=
      List.mem_filter.mpr ⟨inCatalogue,
        (guarded_original_candidate_classifier_has_the_exact_three_local_certificates507 s i ord d verdict).mpr meaning⟩
    have doesMatch : matchRow row = true := by simp [matchRow,row,sourceCandidateWire503]
    have someFound : (rows.find? matchRow).isSome = true :=
      List.find?_isSome.mpr ⟨row,selected,doesMatch⟩
    cases hit : rows.find? matchRow with
    | none => simp [hit] at someFound
    | some out =>
      have opts := List.find?_some hit
      have sameToken : out.token = localVerdictToken503 verdict := (of_decide_eq_true opts).2.2.2
      have valid := List.mem_filter.mp (List.mem_of_find?_eq_some hit)
      have agrees := distinct_candidate_verdicts_do_not_share_the_same_catalogue_token503
        ((canonicalTokenAtRosterEntry507 valid.1).symm.trans sameToken)
      exact ⟨localVerdictToken503 verdict,Option.map_eq_some_iff.mpr ⟨out,hit,agrees⟩⟩

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
