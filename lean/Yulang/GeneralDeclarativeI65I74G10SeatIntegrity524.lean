import Yulang.GeneralDeclarativeI65I74G10Election524

namespace Yulang.GeneralDeclarativeI65.I72.OriginalElection524

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open CandidateTape485
open MergedAmbiguity522 (Assessment522 G09OriginalReader522)
open GeneralDeclarations (Declaration)

theorem original_marks_preserve_the_full_visible_length524
    {p : FullProblem} {s : SourceLedger502 p} {read : G09OriginalReader522 s}
    {i ds marks} (seen : OriginalMarks524 read i ds marks) : marks.length = ds.length := by
  induction seen with
  | nil => rfl
  | cons _ _ _ _ ih => simp [ih]

def WitnessedMark524 {p : FullProblem} {s : SourceLedger502 p}
    (read : G09OriginalReader522 s) (i : Nat) (d : Declaration) (row : MarkedSeat524) : Prop :=
  row.seat.visible = i ∧ row.seat.id = d.id ∧
    ∃ (seat : OriginalRosterCell485 p i (row.seat.raw,d))
      (a : Assessment522 s i row.seat.raw d),
      read i row.seat.raw d seat = some a ∧ SourceMark524 a row.mark

theorem every_exact_report_cell_is_read_from_its_same_visible_and_authored_address524
    {p : FullProblem} {s : SourceLedger502 p} {read : G09OriginalReader522 s}
    {i ds marks} (seen : OriginalMarks524 read i ds marks)
    (j : Nat) (d : Declaration) (listed : ds[j]? = some d) :
    ∃ row : MarkedSeat524, marks[j]? = some row ∧ WitnessedMark524 read (i+j) d row := by
  induction seen generalizing j with
  | nil => simp at listed
  | @cons i raw authored tail evidence mark rest seat readAt markAt whole ih =>
    cases j with
    | zero =>
      have eq : authored = d := Option.some.inj listed
      subst d
      exact ⟨⟨⟨i,raw,authored.id⟩,mark⟩,rfl,rfl,rfl,seat,evidence,readAt,markAt⟩
    | succ j =>
      have next : i + j.succ = i + 1 + j := by omega
      obtain ⟨row,here,certificate⟩ := ih j listed
      exact ⟨row,here,next.symm ▸ certificate⟩

theorem exact_original_marks_are_unique_across_proofs_for_the_same_original_reader524
    {p : FullProblem} {s : SourceLedger502 p} {read : G09OriginalReader522 s}
    {i ds left right} (first : OriginalMarks524 read i ds left)
    (second : OriginalMarks524 read i ds right) : left = right := by
  have lifted := read_reflects_the_entire_independent_visible_and_raw_mark_list524 read i ds
  exact Option.some.inj ((lifted left).mpr first |>.symm.trans ((lifted right).mpr second))

theorem an_unread_original_candidate_cannot_be_labelled_mismatch_or_defer_or_matched524
    {p : FullProblem} {s : SourceLedger502 p} {read : G09OriginalReader522 s}
    {i ds j ord d} (listed : ds[j]? = some d)
    (physical : OriginalRosterCell485 p (i+j) (ord,d))
    (missing : read (i+j) ord d physical = none) :
    readOriginalMarks524 read i ds = none := by
  cases scan : readOriginalMarks524 read i ds with
  | none => rfl
  | some marks =>
    have independent := (read_reflects_the_entire_independent_visible_and_raw_mark_list524 ..).mp scan
    obtain ⟨row,_,_,_,atRow,a,accepted,_⟩ :=
      every_exact_report_cell_is_read_from_its_same_visible_and_authored_address524 independent j d listed
    have sameRaw : row.seat.raw = ord := congrArg Prod.fst <| Option.some.inj
      (((roster_cell_reads_exactly_its_two_original_slots485 ..).mpr atRow).symm.trans
        ((roster_cell_reads_exactly_its_two_original_slots485 ..).mpr physical))
    subst ord
    rw [missing] at accepted
    cases accepted

theorem a_report_with_an_omitted_or_added_visible_seat_cannot_pass524
    {p : FullProblem} {s : SourceLedger502 p} {read : G09OriginalReader522 s}
    (marks : List MarkedSeat524) (different : marks.length ≠ (visible485 p).length) :
    checkOriginalMarks524 read marks = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  exact different (original_marks_preserve_the_full_visible_length524
    ((original_mark_checker_is_sound_and_complete524 ..).mp yes))

theorem a_selected_original_seat_has_authored_positive_evidence_at_its_original_ordinal524
    {p : FullProblem} {s : SourceLedger502 p} {read : G09OriginalReader522 s}
    {gate selected} (chosen : electOriginalSeat524 read gate = some selected) :
    ∃ (d : Declaration) (seat : OriginalRosterCell485 p selected.visible (selected.raw,d))
      (a : Assessment522 s selected.visible selected.raw d),
      d.id = selected.id ∧ read selected.visible selected.raw d seat = some a ∧ SourceMark524 a .matched := by
  obtain ⟨marks,source,_,_,_,one⟩ :=
    (original_election_is_exactly_unique_matched_seat_of_complete_independent_list524 ..).mp chosen
  have matched : selected ∈ (marks.filter (·.mark == .matched)).map (·.seat) :=
    one.symm ▸ List.mem_cons_self
  obtain ⟨row,inside,rfl⟩ := List.mem_map.mp matched
  obtain ⟨member,mark⟩ := List.mem_filter.mp inside
  obtain ⟨j,located⟩ := List.mem_iff_getElem?.mp member
  have jlt : j < (visible485 p).length := by
    rw [← original_marks_preserve_the_full_visible_length524 source]
    exact List.getElem?_eq_some_iff.mp located |>.choose
  let d := (visible485 p)[j]
  have listed : (visible485 p)[j]? = some d := List.getElem?_eq_getElem jlt
  obtain ⟨precise,seen,certificate⟩ :=
    every_exact_report_cell_is_read_from_its_same_visible_and_authored_address524 source j d listed
  cases Option.some.inj (seen.symm.trans located)
  have checked : WitnessedMark524 read j d row := Nat.zero_add j ▸ certificate
  obtain ⟨idx,id,atRow,a,readAt,means⟩ := checked
  have aMatch : row.mark = .matched := beq_iff_eq.mp mark
  subst j
  exact ⟨d,atRow,a,id.symm,readAt,aMatch ▸ means⟩

end Yulang.GeneralDeclarativeI65.I72.OriginalElection524
