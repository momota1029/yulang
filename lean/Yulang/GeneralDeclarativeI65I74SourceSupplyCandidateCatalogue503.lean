import Yulang.GeneralDeclarativeI65I74SourceSupplyAdapters502

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open RetainedFull445 (FullProblem)
open CandidateTape485
open GeneralDeclarations (Declaration)

def sourceRosterCatalogue503 (p : FullProblem) : List (Nat × Nat × Declaration) :=
  (List.range (visible485 p).length).filterMap fun i =>
    (rosterCell485 p i).map fun (ord,d) => (i,ord,d)

theorem original_roster_cell_is_exactly_a_catalogue_entry503
    (p : FullProblem) (i ord : Nat) (d : Declaration) :
    (i,ord,d) ∈ sourceRosterCatalogue503 p ↔ OriginalRosterCell485 p i (ord,d) := by
  constructor
  · intro seen
    obtain ⟨k,_,coded⟩ := List.mem_filterMap.mp seen
    obtain ⟨⟨order,decl⟩,got,matchRow⟩ := Option.map_eq_some_iff.mp coded
    simp only [Prod.mk.injEq] at matchRow
    obtain ⟨rfl,rfl,rfl⟩ := matchRow
    exact (roster_cell_reads_exactly_its_two_original_slots485 ..).mp got
  · intro actual
    have idx := (List.getElem?_eq_some_iff.mp actual.1).choose
    have got := (roster_cell_reads_exactly_its_two_original_slots485 ..).mpr actual
    exact List.mem_filterMap.mpr ⟨i,List.mem_range.mpr idx,by simp [got]⟩

def localVerdictToken503 : G05LocalVerdict487 → List Nat
  | .rigidMatch => [0]
  | .rigidMismatch => [1]
  | .unresolved => [2]

theorem distinct_candidate_verdicts_do_not_share_the_same_catalogue_token503
    {one other : G05LocalVerdict487} (same : localVerdictToken503 one = localVerdictToken503 other) :
    one = other := by
  cases one <;> cases other <;> simp_all [localVerdictToken503]

def sourceCandidateWire503 (i ord : Nat) (d : Declaration)
    (v : G05LocalVerdict487) : CandidateReceipt502 := ⟨i,ord,d,localVerdictToken503 v,v⟩

def sourceCandidateSuperset503 (p : FullProblem) : List CandidateReceipt502 :=
  (sourceRosterCatalogue503 p).flatMap fun (i,ord,d) =>
    [sourceCandidateWire503 i ord d .rigidMatch,
     sourceCandidateWire503 i ord d .rigidMismatch,
     sourceCandidateWire503 i ord d .unresolved]

theorem independently_meaningful_candidates_fit_inside_the_finite_roster_superset503
    {p : FullProblem} (s : SourceLedger502 p) {i ord : Nat} {d : Declaration} {v : G05LocalVerdict487}
    (meaning : LocalVerdict502 s i ord d v) :
    sourceCandidateWire503 i ord d v ∈ sourceCandidateSuperset503 p := by
  refine List.mem_flatMap.mpr ⟨(i,ord,d),(original_roster_cell_is_exactly_a_catalogue_entry503 ..).mpr meaning.1,?_⟩
  cases v <;> simp

def chooseCandidateCatalogue503 {p : FullProblem} (positive : CandidateReceipt502 → Bool) :
    List CandidateReceipt502 :=
  (sourceCandidateSuperset503 p).filter positive

private theorem validSupersetRowToken503 {p : FullProblem} {row : CandidateReceipt502}
    (member : row ∈ sourceCandidateSuperset503 p) : row.token = localVerdictToken503 row.verdict := by
  obtain ⟨⟨i,ord,d⟩,_,known⟩ := List.mem_flatMap.mp member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at known
  rcases known with rfl|rfl|rfl <;> rfl

theorem any_exact_independent_classifier_compiles_to_the_existing_G05_receipt_protocol503
    {p : FullProblem} (s : SourceLedger502 p) (positive : CandidateReceipt502 → Bool)
    (classifies : ∀ row ∈ sourceCandidateSuperset503 p, positive row = true ↔
        LocalVerdict502 s row.index row.ordinal row.declaration row.verdict) :
    G05ExactLocalProtocol487 (readCandidateReceipt502 (chooseCandidateCatalogue503 (p := p) positive))
      (LocalVerdict502 s) := by
  constructor
  · intro i ord d token v replayed
    unfold readCandidateReceipt502 at replayed
    obtain ⟨row,found,thisVerdict⟩ := Option.map_eq_some_iff.mp replayed
    have fromList := List.mem_filter.mp (List.mem_of_find?_eq_some found)
    have ident := List.find?_some found
    simp only [decide_eq_true_eq] at ident
    have meaning := (classifies row fromList.1).mp fromList.2
    rcases ident with ⟨ix,order,decl,_⟩
    simpa only [ix,order,decl,thisVerdict] using meaning
  · intro i ord d verdict meaning
    let row := sourceCandidateWire503 i ord d verdict
    let rows := chooseCandidateCatalogue503 (p := p) positive
    let matchRow : CandidateReceipt502 → Bool := fun r =>
      decide (r.index = i ∧ r.ordinal = ord ∧ r.declaration = d ∧ r.token = localVerdictToken503 verdict)
    have inCatalogue := independently_meaningful_candidates_fit_inside_the_finite_roster_superset503 s meaning
    have selected : row ∈ rows :=
      List.mem_filter.mpr ⟨inCatalogue,(classifies row inCatalogue).mpr meaning⟩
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
        ((validSupersetRowToken503 valid.1).symm.trans sameToken)
      exact ⟨localVerdictToken503 verdict,Option.map_eq_some_iff.mpr ⟨out,hit,agrees⟩⟩

noncomputable def sourceCandidateCatalogue503 {p : FullProblem} (s : SourceLedger502 p) :
    List CandidateReceipt502 := by
  classical
  exact chooseCandidateCatalogue503 (p := p) fun row =>
    decide (LocalVerdict502 s row.index row.ordinal row.declaration row.verdict)

theorem the_finite_G05_local_certificate_exists_for_every_independent_ledger503
    {p : FullProblem} (s : SourceLedger502 p) :
    G05ExactLocalProtocol487 (readCandidateReceipt502 (sourceCandidateCatalogue503 s)) (LocalVerdict502 s) := by
  classical
  exact any_exact_independent_classifier_compiles_to_the_existing_G05_receipt_protocol503 s _ (fun _ _ => by simp)

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
