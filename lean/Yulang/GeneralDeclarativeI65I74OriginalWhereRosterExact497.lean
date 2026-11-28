import Yulang.GeneralDeclarativeI65I74OriginalWhereRoster497

namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414
open GeneralDeclarations (Declaration)
open GeneralDeclarativeWitnessOrigins350 (Table Attached)
open RetainedFull445 (FullProblem)
open CandidateTape485 (visible485 OriginalRosterCell485
  roster_cell_reads_exactly_its_two_original_slots485)

theorem inspected_original_roster_has_every_visible_cell_once497
    {p : FullProblem} {a : RawWhereSpan494} {t : Table}
    {rows : List (Option OriginalWhereCell497)}
    (ran : inspectOriginalWhereRoster497 p a t = .roster rows) :
    rows.length = (visible485 p).length ∧
    ∀ i, (∃ row, rows[i]? = some (some row)) ↔ i < (visible485 p).length := by
  obtain ⟨_,_,rfl⟩ := (original_roster_gate_is_exact497 ..).mp ran
  refine ⟨original_where_roster_length497 ..,fun i => ?_⟩
  simpa only [original_where_roster_preserves_exact_indices497] using
    original_where_cell_exists_iff_visible497 p a t i

theorem decoded_roster_cell_and_original_claim_agree497
    {p : FullProblem} {a : RawWhereSpan494} {t : Table} {i : Nat} {row : OriginalWhereCell497}
    (ran : readOriginalWhereCell497 p a t i = some row) (c : RawTailCandidateClaim493)
    (r : Option OriginalWhereReport496) :
    row.localResult = some (c,r) ↔
      c.index = i ∧ OriginalRosterTailCandidate493 p (a.names .lower) c ∧
        inspectOriginalTailCell497 p a c t = r := by
  obtain ⟨cell,val⟩ := (original_where_cell_exact497 ..).mp ran
  have orig := (roster_cell_reads_exactly_its_two_original_slots485 ..).mpr cell
  have decode : decodeOriginalTail497 p (a.names .lower) i =
      decodeTailCell497 p (a.names .lower) i row.ordinal row.declaration := by
    simp [decodeOriginalTail497,orig]
  rw [val,← decode, ← and_assoc, ← decode_original_tail_exact497]
  cases decodeOriginalTail497 p (a.names .lower) i <;> simp [and_congr_right_iff]
  intro same
  subst c
  rfl

theorem an_original_roster_result_at_i_is_exact497
    {p : FullProblem} {a : RawWhereSpan494} {t : Table}
    {rows : List (Option OriginalWhereCell497)} {i : Nat} {row : OriginalWhereCell497}
    (ran : inspectOriginalWhereRoster497 p a t = .roster rows)
    (atI : rows[i]? = some (some row))
    (att : Attached p.old.state.core.current.ordinary t)
    (c : RawTailCandidateClaim493) (r : OriginalWhereReport496) :
    row.localResult = some (c,some r) ↔
      c.index = i ∧ OriginalRosterTailCandidate493 p (a.names .lower) c ∧
        OriginalWhereReportMeaning496 att a c r := by
  obtain ⟨safe,_,same⟩ := (original_roster_gate_is_exact497 ..).mp ran
  rw [same] at atI
  have read := (original_where_roster_preserves_exact_indices497 ..).mp atI
  rw [decoded_roster_cell_and_original_claim_agree497 read,
    original_cell_inspection_is_c496_off_raw_root497 _ _ _ _ safe,
    ← check_original_where_report_exact496 att a c r]
  simp [checkOriginalWhereReport496]

theorem a_present_roster_cell_is_outside_iff_no_literal_claim497
    {p : FullProblem} {a : RawWhereSpan494} {t : Table} {i : Nat} {row : OriginalWhereCell497}
    (ran : readOriginalWhereCell497 p a t i = some row) :
    row.localResult = none ↔
      ¬ ∃ c, c.index = i ∧ OriginalRosterTailCandidate493 p (a.names .lower) c := by
  obtain ⟨cell,val⟩ := (original_where_cell_exact497 ..).mp ran
  have orig := (roster_cell_reads_exactly_its_two_original_slots485 ..).mpr cell
  have decode : decodeOriginalTail497 p (a.names .lower) i =
      decodeTailCell497 p (a.names .lower) i row.ordinal row.declaration := by
    simp [decodeOriginalTail497,orig]
  rw [val,← decode]
  simp only [Option.map_eq_none_iff]
  constructor
  · intro no
    rintro ⟨c,atI,shape⟩
    have yes := (decode_original_tail_exact497 ..).mpr ⟨atI,shape⟩
    rw [no] at yes
    cases yes
  · intro absent
    cases h : decodeOriginalTail497 p (a.names .lower) i with
    | none => rfl
    | some c => exact False.elim (absent ⟨c,(decode_original_tail_exact497 ..).mp h⟩)

theorem an_unreported_literal_cell_is_not_a_pending_marker497
    {p : FullProblem} {a : RawWhereSpan494} {t : Table}
    {rows : List (Option OriginalWhereCell497)} {i : Nat} {row : OriginalWhereCell497}
    (ran : inspectOriginalWhereRoster497 p a t = .roster rows)
    (atI : rows[i]? = some (some row)) (att : Attached p.old.state.core.current.ordinary t)
    (c : RawTailCandidateClaim493) :
    row.localResult = some (c,none) ↔
      c.index = i ∧ OriginalRosterTailCandidate493 p (a.names .lower) c ∧
      ¬ ∃ r, OriginalWhereReportMeaning496 att a c r := by
  obtain ⟨safe,_,same⟩ := (original_roster_gate_is_exact497 ..).mp ran
  rw [same] at atI
  have read := (original_where_roster_preserves_exact_indices497 ..).mp atI
  rw [decoded_roster_cell_and_original_claim_agree497 read,
    original_cell_inspection_is_c496_off_raw_root497 _ _ _ _ safe]
  have lack : originalWhereReport496 p a c t = none ↔ ¬ ∃ r, OriginalWhereReportMeaning496 att a c r := by
    constructor
    · intro no
      rintro ⟨r,yes⟩
      have check := of_decide_eq_true ((check_original_where_report_exact496 att a c r).mpr yes)
      rw [no] at check
      cases check
    · intro none
      cases h : originalWhereReport496 p a c t with
      | none => rfl
      | some r => exact False.elim (none ⟨r,(check_original_where_report_exact496 att a c r).mp
          (decide_eq_true h)⟩)
  rw [lack]

end Yulang.GeneralDeclarativeI65.I72.OpenTail414
