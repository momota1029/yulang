import Yulang.GeneralDeclarativeI65I74G10SeatIntegrity524
import Yulang.GeneralDeclarativeI65I74G08OpenAuthorityMeaning519

namespace Yulang.GeneralDeclarativeI65.I72.OriginalElection524

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open CandidateTape485
open MergedAmbiguity522 (G09OriginalReader522)
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)
open WholeMerge517
open GeneralDeclarativePriority321 (RootRecurs)

theorem original_mark_and_signed_k2_reads_have_identical_uncompressed_ordinals524
    {p : FullProblem} {s : SourceLedger502 p} {read : G09OriginalReader522 s}
    {marks : List MarkedSeat524} {recurs : Nat → Prop} {bits : List (Nat × Bool)}
    (source : OriginalMarks524 read 0 (visible485 p) marks)
    (signs : G05ExactSignedRoster489 p recurs bits) :
    marks.map (·.seat.raw) = bits.map Prod.fst := by
  apply List.ext_getElem?
  intro j
  have lm := original_marks_preserve_the_full_visible_length524 source
  by_cases bound : j < (visible485 p).length
  · let i : Fin (visible485 p).length := ⟨j,bound⟩
    obtain ⟨ord,d,flag,signed,atBit,_⟩ := signs.2 i
    have listed : (visible485 p)[j]? = some d := signed.1
    obtain ⟨row,atMark,seen⟩ :=
      every_exact_report_cell_is_read_from_its_same_visible_and_authored_address524 source j d listed
    have checked : WitnessedMark524 read j d row := Nat.zero_add j ▸ seen
    obtain ⟨_,_,sameSeat,_,_,_⟩ := checked
    have eq := Option.some.inj
      (((roster_cell_reads_exactly_its_two_original_slots485 ..).mpr sameSeat).symm.trans
        ((roster_cell_reads_exactly_its_two_original_slots485 ..).mpr signed))
    have raw : row.seat.raw = ord := congrArg Prod.fst eq
    change bits[j]? = some (ord,flag) at atBit
    simp [List.getElem?_map,atMark,atBit,raw]
  · have mb : marks.length ≤ j := Nat.le_of_not_gt (by simpa [lm] using bound)
    have sb : bits.length ≤ j := Nat.le_of_not_gt (by simpa [signs.1] using bound)
    simp [List.getElem?_map,List.getElem?_eq_none mb,List.getElem?_eq_none sb]

theorem exact_signed_gate_is_all_safe_iff_no_independent_return_in_any_physical_seat524
    {p : FullProblem} {recurs : Nat → Prop} {bits : List (Nat × Bool)}
    (h : G05ExactSignedRoster489 p recurs bits) :
    gate485 bits = .allSafe (bits.map Prod.fst) ↔ ∀ i : Fin (visible485 p).length, ¬recurs i.val := by
  rw [safe_before_election_means_every_exact_slot_has_negative_result485]
  simp only [true_and]
  constructor
  · intro no i yes
    obtain ⟨ord,d,flag,_,atBit,meaning⟩ := h.2 i
    exact no ord (List.mem_of_getElem? (meaning.mpr yes ▸ atBit))
  · intro no ord recorded
    obtain ⟨i,atBit⟩ := List.mem_iff_getElem?.mp recorded
    have bound := (List.getElem?_eq_some_iff.mp atBit).choose
    let j : Fin (visible485 p).length := ⟨i,h.1 ▸ bound⟩
    obtain ⟨other,d,flag,_,signed,meaning⟩ := h.2 j
    have same : some (ord,true) = some (other,flag) := atBit.symm.trans signed
    exact no j (meaning.mp (congrArg Prod.snd (Option.some.inj same)).symm)

def signedOriginalSeat524 {p : FullProblem} {s : SourceLedger502 p} {n : Nat}
    (read : G09OriginalReader522 s) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (receipt : G05SignedReceipt489 n) : Option Seat524 :=
  electOriginalSeat524 read (gateOpenRoster519 p gd pos rel coords permit receipt)

theorem g10_election_is_exact_against_independent_signed_K2_on_the_same_complete_source524
    {p : FullProblem} {s : SourceLedger502 p} {n : Nat}
    (read : G09OriginalReader522 s) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (receipt : G05SignedReceipt489 n)
    (Allowed : Nat → CandidateVisitKey485 n → Prop)
    (lawful : ∀ ord key, permit ord key = true ↔ Allowed ord key) (selected : Seat524) :
    signedOriginalSeat524 read gd pos rel coords permit receipt = some selected ↔
      ∃ marks bits, OriginalMarks524 read 0 (visible485 p) marks ∧
        readOpenSignedRoster519 p gd pos rel coords permit receipt = some bits ∧
        ¬ RootRecurs p.old.state.core.current.ordinary p.old.root.demand ∧
        (∀ i : Fin (visible485 p).length, ¬IndependentOpenReturn519 p gd pos rel coords Allowed i.val) ∧
        (∀ row ∈ marks, row.mark ≠ .deferred) ∧
        (marks.filter (·.mark == .matched)).map (·.seat) = [selected] := by
  unfold signedOriginalSeat524
  rw [original_election_is_exactly_unique_matched_seat_of_complete_independent_list524]
  constructor
  · rintro ⟨marks,source,root,gate,noWait,one⟩
    cases h : readOpenSignedRoster519 p gd pos rel coords permit receipt with
    | none => simp [gateOpenRoster519,h] at gate
    | some bits =>
      have certified := the_open_signed_roster_is_exact_for_every_independent_original_return519
        p gd pos rel coords permit receipt Allowed lawful h
      have ordinals := original_mark_and_signed_k2_reads_have_identical_uncompressed_ordinals524 source certified
      have allSafe : gate485 bits = .allSafe (bits.map Prod.fst) := by
        simpa [gateOpenRoster519,h,ordinals] using gate
      exact ⟨marks,bits,source,rfl,root,
        (exact_signed_gate_is_all_safe_iff_no_independent_return_in_any_physical_seat524 certified).mp allSafe,
        noWait,one⟩
  · rintro ⟨marks,bits,source,h,root,noRec,noWait,one⟩
    have certified := the_open_signed_roster_is_exact_for_every_independent_original_return519
      p gd pos rel coords permit receipt Allowed lawful h
    have ordinals := original_mark_and_signed_k2_reads_have_identical_uncompressed_ordinals524 source certified
    have allSafe :=
      (exact_signed_gate_is_all_safe_iff_no_independent_return_in_any_physical_seat524 certified).mpr noRec
    exact ⟨marks,source,root,by simp [gateOpenRoster519,h,allSafe,ordinals],noWait,one⟩

end Yulang.GeneralDeclarativeI65.I72.OriginalElection524
