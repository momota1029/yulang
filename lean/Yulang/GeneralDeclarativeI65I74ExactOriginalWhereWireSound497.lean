import Yulang.GeneralDeclarativeI65I74ExactOriginalWhereWire497

namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414
open GeneralDeclarativeWitnessOrigins350 (Table Attached)
open RetainedFull445 (FullProblem)
open CandidateTape485 (visible485)

theorem literal_claim_index_is_in_the_actual_roster497
    {p : FullProblem} {a : RawTailNames493} {c : RawTailCandidateClaim493} {i : Nat}
    (atI : c.index = i) (present : OriginalRosterTailCandidate493 p a c) :
    i < (visible485 p).length := by
  obtain ⟨_,cell,_⟩ := present
  exact atI ▸ (List.getElem?_eq_some_iff.mp cell.1).1

theorem scanned_where_wire_availability_exact497
    {p : FullProblem} {t : Table} {rows : List (Option OriginalWhereInventoryRow497)}
    (ran : inspectOriginalWhereInventory497 p t = .inventory rows)
    (att : Attached p.old.state.core.current.ordinary t) (w : OriginalAvailabilityWire497) :
    checkOriginalAvailabilityRows497 rows w = true ↔
      ∃ r, OriginalAvailabilityMeaning497 att w.index r ∧ r.wire = w := by
  rw [availability_rows_check_returns_only_the_exact_read_cell497]
  constructor
  · rintro ⟨row,found,r,seen,key⟩
    have families := original_inventory_checked_cell_has_two_exact_receipt_families497
      ran att w.index row found
    exact ⟨r,(families.2.1 r).mp seen,key⟩
  · rintro ⟨r,rel,key⟩
    have within := literal_claim_index_is_in_the_actual_roster497 rel.1 rel.2.1
    have eq := (original_inventory_has_its_two_independent_input_gates497 ..).mp ran |>.2.2
    obtain ⟨row,seen⟩ := (inventory_rows_reflect_original_indices_without_holes497 p t w.index).mpr within
    rw [← eq] at seen
    have families := original_inventory_checked_cell_has_two_exact_receipt_families497
      ran att w.index row seen
    exact ⟨row,seen,r,(families.2.1 r).mpr rel,key⟩

theorem scanned_where_wire_mismatch_exact497
    {p : FullProblem} {t : Table} {rows : List (Option OriginalWhereInventoryRow497)}
    (ran : inspectOriginalWhereInventory497 p t = .inventory rows)
    (att : Attached p.old.state.core.current.ordinary t) (w : OriginalCenterConflictWire497) :
    checkOriginalMismatchRows497 rows w = true ↔
      ∃ r, OriginalCenterConflictMeaning497 att w.index r ∧ r.wire = w := by
  rw [mismatch_rows_check_returns_only_the_exact_read_cell497]
  constructor
  · rintro ⟨row,found,r,seen,key⟩
    have families := original_inventory_checked_cell_has_two_exact_receipt_families497
      ran att w.index row found
    exact ⟨r,(families.2.2 r).mp seen,key⟩
  · rintro ⟨r,rel,key⟩
    have within := literal_claim_index_is_in_the_actual_roster497 rel.2.1 rel.2.2.1
    have eq := (original_inventory_has_its_two_independent_input_gates497 ..).mp ran |>.2.2
    obtain ⟨row,seen⟩ := (inventory_rows_reflect_original_indices_without_holes497 p t w.index).mpr within
    rw [← eq] at seen
    have families := original_inventory_checked_cell_has_two_exact_receipt_families497
      ran att w.index row seen
    exact ⟨row,seen,r,(families.2.2 r).mpr rel,key⟩

theorem exact_original_where_wire_iff_independent_meaning497
    (p : FullProblem) (t : Table) (w : ExactOriginalWhereWire497) :
    checkExactOriginalWhereWire497 p t w = true ↔ ExactOriginalWhereWireMeaning497 p t w := by
  unfold checkExactOriginalWhereWire497
  rw [factored_original_where_inventory_is_exact_for_every_packet497]
  cases observed : inspectOriginalWhereInventory497 p t with
  | rawRootCycle =>
    have root := (actual_raw_root_preempts_the_whole_original_inventory497 p t).mp observed
    cases w with
    | rawRootCycle => simpa [ExactOriginalWhereWireMeaning497] using root
    | availability w =>
      simp only [Bool.false_eq_true, false_iff]
      exact fun h => availability_wire_meaning_is_off_the_actual_raw_root497 h root
    | mismatch w => simp [ExactOriginalWhereWireMeaning497,root]
  | malformedPhysicalTable =>
    obtain ⟨safe,bad⟩ := (no_malformed_physical_packet_is_turned_into_a_cell_outcome497 p t).mp observed
    cases w with
    | rawRootCycle => simp [ExactOriginalWhereWireMeaning497,safe]
    | availability w =>
      simp only [ExactOriginalWhereWireMeaning497,Bool.false_eq_true,false_iff]
      intro ⟨att,_,_,_⟩
      exact bad ⟨att⟩
    | mismatch w =>
      simp only [ExactOriginalWhereWireMeaning497,Bool.false_eq_true,false_iff]
      intro ⟨_,att,_,_,_⟩
      exact bad ⟨att⟩
  | inventory rows =>
    obtain ⟨safe,⟨att⟩,_⟩ := (original_inventory_has_its_two_independent_input_gates497 ..).mp observed
    cases w with
    | rawRootCycle => simp [ExactOriginalWhereWireMeaning497,safe]
    | availability w =>
      simp only [ExactOriginalWhereWireMeaning497]
      exact ⟨fun yes => ⟨att,(scanned_where_wire_availability_exact497 observed att w).mp yes⟩,
        fun ⟨supplied,yes⟩ => (scanned_where_wire_availability_exact497 observed supplied w).mpr yes⟩
    | mismatch w =>
      simp only [ExactOriginalWhereWireMeaning497]
      exact ⟨fun yes => ⟨safe,att,(scanned_where_wire_mismatch_exact497 observed att w).mp yes⟩,
        fun ⟨_,supplied,yes⟩ => (scanned_where_wire_mismatch_exact497 observed supplied w).mpr yes⟩

theorem actual_raw_root_precludes_any_candidate_local_wire497
    (p : FullProblem) (t : Table) (root : RootCycle p.old.state p.old.root)
    (a : OriginalAvailabilityWire497) (x : OriginalCenterConflictWire497) :
    checkExactOriginalWhereWire497 p t (.availability a) = false ∧
      checkExactOriginalWhereWire497 p t (.mismatch x) = false := by
  have observed := (actual_raw_root_preempts_the_whole_original_inventory497 p t).mpr root
  simp [checkExactOriginalWhereWire497,factored_original_where_inventory_is_exact_for_every_packet497,
    observed]

end Yulang.GeneralDeclarativeI65.I72.OpenTail414
