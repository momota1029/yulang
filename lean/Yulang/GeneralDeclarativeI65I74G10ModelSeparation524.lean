import Yulang.GeneralDeclarativeI65I74G10SignedElection524
import Yulang.GeneralDeclarativeI65I74G09GroupedSourceSeparation522
import Yulang.GeneralDeclarativeI65I74G09AllCandidateModel522

namespace Yulang.GeneralDeclarativeI65.I72.OriginalElection524

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open MergedAmbiguity522
open WholeMerge517
open CandidateTape485
open GeneralDeclarations (Declaration)
open GeneralDeclarativeI65 (rigid_candidate_excludes_a_source_head)

def NoSupportedG10Positive524 {p : FullProblem} (s : SourceLedger502 p) (i raw : Nat) (d : Declaration) : Prop :=
  ¬ Nonempty (PositiveOriginalCandidate518 p (PlainSourceRows518 s) raw d) ∧
  ¬ Nonempty (GroupedG09Match522 s i raw d)

theorem every_actual_incompatible_mark_rules_out_all_three_supported_positive_lanes_in_any_old_fit524
    {p : FullProblem} {s : SourceLedger502 p} {i raw d}
    (cell : OriginalRosterCell485 p i (raw,d))
    (a : Assessment522 s i raw d) (tag : SourceMark524 a .incompatible)
    (m : I72.Model) (fit : Fits p.old.state m) : NoSupportedG10Positive524 s i raw d := by
  cases tag with
  | rigid miss =>
    constructor
    · rintro ⟨one⟩
      cases one with
      | legacy original => exact rigid_candidate_excludes_a_source_head miss original.head m fit
      | wholePlain plain => exact
          verified_whole_plain_candidate_and_an_original_native_miss_at_the_same_row_are_disjoint518 plain miss
    · rintro ⟨grouped⟩
      exact (the_same_grouped_candidate_cannot_be_a_bare_rigid_miss_or_a_bare_waiting_application522 grouped).1 ⟨miss⟩
  | guarded clash =>
    constructor
    · rintro ⟨one⟩
      cases one with
      | legacy original => exact
          a_guarded_outer_rival_excludes_also_the_exact_legacy_named_joined_lane520 cell clash m fit ⟨original.head⟩
      | wholePlain plain => exact
          (guarded_true_outer_rival_excludes_both_legacy_and_new_whole_plain_in_every_old_fit520 cell clash m fit).2 _ ⟨plain⟩
    · intro grouped
      obtain ⟨grouped⟩ := grouped
      exact no_guarded_negative_is_supported_at_the_same_actual_grouped_candidate_in_any_old_fit522 grouped m fit ⟨clash⟩

theorem all_other_original_visible_seats_of_a_g10_winner_are_actual_model_sound_misses524
    {p : FullProblem} {s : SourceLedger502 p} {read : G09OriginalReader522 s}
    {gate selected} (yes : electOriginalSeat524 read gate = some selected)
    (j raw : Nat) (d : Declaration) (physical : OriginalRosterCell485 p j (raw,d))
    (different : j ≠ selected.visible) (m : I72.Model) (fit : Fits p.old.state m) :
    NoSupportedG10Positive524 s j raw d := by
  obtain ⟨marks,source,_,_,noWait,unique⟩ :=
    (original_election_is_exactly_unique_matched_seat_of_complete_independent_list524 ..).mp yes
  obtain ⟨row,seen,checked⟩ :=
    every_exact_report_cell_is_read_from_its_same_visible_and_authored_address524 source j d physical.1
  have atJ : WitnessedMark524 read j d row := Nat.zero_add j ▸ checked
  obtain ⟨idx,_,atRow,a,_,actual⟩ := atJ
  have rawSame : row.seat.raw = raw := congrArg Prod.fst <| Option.some.inj
    (((roster_cell_reads_exactly_its_two_original_slots485 ..).mpr atRow).symm.trans
      ((roster_cell_reads_exactly_its_two_original_slots485 ..).mpr physical))
  subst raw
  have member := List.mem_of_getElem? seen
  have tag : row.mark = .incompatible := by
    cases h : row.mark with
    | incompatible => rfl
    | deferred => exact False.elim (noWait row member h)
    | matched =>
      have hit : row.seat ∈ (marks.filter (·.mark == .matched)).map (·.seat) :=
        List.mem_map.mpr ⟨row,List.mem_filter.mpr ⟨member,beq_iff_eq.mpr h⟩,rfl⟩
      rw [unique] at hit
      exact False.elim (different (idx.symm.trans (congrArg Seat524.visible (List.mem_singleton.mp hit))))
  exact every_actual_incompatible_mark_rules_out_all_three_supported_positive_lanes_in_any_old_fit524
    atRow a (tag ▸ actual) m fit

theorem a_g10_winner_has_real_preoutput_input_meaning_in_each_fixed_old_model524
    {p : FullProblem} {s : SourceLedger502 p} {read : G09OriginalReader522 s}
    {gate selected} (yes : electOriginalSeat524 read gate = some selected)
    (m : I72.Model) (fit : FitsFull p.state m) :
    ∃ (d : Declaration) (seat : OriginalRosterCell485 p selected.visible (selected.raw,d))
      (a : Assessment522 s selected.visible selected.raw d),
      d.id = selected.id ∧ read selected.visible selected.raw d seat = some a ∧ G09CandidateMeaning522 a m := by
  obtain ⟨d,seat,a,identity,found,mark⟩ :=
    a_selected_original_seat_has_authored_positive_evidence_at_its_original_ordinal524 yes
  have matchBit : a.isMatch = true := by cases mark <;> rfl
  exact ⟨d,seat,a,identity,found,every_positive_assessment_has_its_original_input_meaning_in_every_single_old_model522
    a m fit.1 matchBit⟩

end Yulang.GeneralDeclarativeI65.I72.OriginalElection524
