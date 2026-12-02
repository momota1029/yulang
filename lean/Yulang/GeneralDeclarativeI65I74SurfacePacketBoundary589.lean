import Yulang.GeneralDeclarativeI65I74SurfaceExactAcceptanceExamples589

/-! The wrapper receives a File, never an externally selected problem.
An explicit example shows why arbitrary bare Packet inputs do not
satisfy the same provenance theorem. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3
namespace Acceptance589

open Runner588
open SurfaceA1Goal570.Positive

theorem check_source_tag_uses_original_and_occurrence_but_not_supplied_problem
    {p p' : Packet} (original : p.original = p'.original) (occ : p.occurrence = p'.occurrence)
    (r : SelectedReport) (w : SurfaceWire) :
    check surfaceRunner588 p (.source r) (.source w) =
      check surfaceRunner588 p' (.source r) (.source w) := by
  simp [check,surfaceRunner588,original,occ]

theorem accepted_bare_packet_can_have_wrong_physical_occurrence
    {f : File} {q : Nat} {c : Call} {p : Packet} {r : SelectedReport} {w : SurfaceWire}
    (sc : SyntaxScope f) (ca : CallAt f q c) (lp : surfaceRunner588.lower f q = some p)
    (ok : checkOriginalFile588 f q (.source r) (.source w) = true) :
    ∃ other : Packet, other.original = f ∧ other.occurrence = q ∧
      other.problem.root.occurrence = [] ∧
      check surfaceRunner588 other (.source r) (.source w) = true ∧
      ¬ SamePacket f q c other ∧ surfaceRunner588.lower f q ≠ some other := by
  let other : Packet := { p with problem :=
    { p.problem with root := { p.problem.root with occurrence := [] }}}
  have noSame : ¬ SamePacket f q c other := by
    intro same
    have bad : ([] : List Nat) = [q] := same.2.2.2.1
    contradiction
  obtain ⟨_,origin,oc,_⟩ := common_lowered_packet_has_original_root_and_context sc ca lp
  have direct : check surfaceRunner588 p (.source r) (.source w) = true := by
    simpa [checkOriginalFile588,lp] using ok
  have bare : check surfaceRunner588 other (.source r) (.source w) = true :=
    (check_source_tag_uses_original_and_occurrence_but_not_supplied_problem rfl rfl r w).trans direct
  refine ⟨other,origin,oc,rfl,bare,noSame,?_⟩
  exact fun newLower => noSame (common_lowered_packet_has_original_root_and_context sc ca newLower).2

theorem actual_seed_separates_the_file_gate_from_an_external_packet_claim :
    ∃ p other r w, surfaceRunner588.lower seedFile 10 = some p ∧
      r.dictionary = seedDictionary ∧ checkOriginalFile588 seedFile 10 (.source r) (.source w) = true ∧
      check surfaceRunner588 other (.source r) (.source w) = true ∧
      other.problem.root.occurrence = [] ∧ ¬ SamePacket seedFile 10 seedCall other ∧
      surfaceRunner588.lower seedFile 10 ≠ some other := by
  obtain ⟨p,r,w,lp,_,ids,ok⟩ := actual_seed_satisfies_exact_reference_and_is_accepted
  obtain ⟨other,_,_,row,pass,noSame,noLower⟩ :=
    accepted_bare_packet_can_have_wrong_physical_occurrence seed_scope seed_call lp ok
  exact ⟨p,other,r,w,lp,ids,ok,pass,row,noSame,noLower⟩

/-- The empty/invalid outcome at the File gate never has to be a source
type error. The gate certifies supplied positives, not all diagnostics. -/
theorem file_has_a_positive_pair_iff_independent_election (f : File) (q : Nat) :
    (∃ r w, checkOriginalFile588 f q (.source r) (.source w) = true) ↔
    SyntaxScope f ∧ ∃ c d, CallAt f q c ∧ SelectsDictionary f c d := by
  constructor
  · rintro ⟨r,w,ok⟩
    obtain ⟨sc,c,p,s,ca,lp,_,_,rep,_,_,_⟩ := (file_gate_exact_without_caller_premises f q r w).mp ok
    exact ⟨sc,c,r.dictionary,ca,s,rep.1,rep.2.1⟩
  · rintro ⟨sc,c,d,ca,ind⟩
    obtain ⟨p,r,w,lp,ids,ok⟩ := actual_independent_dictionary_gets_a_checked_original_file sc ca ind
    exact ⟨r,w,ok⟩

end Acceptance589
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3
