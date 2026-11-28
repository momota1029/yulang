import Yulang.GeneralDeclarativeI65I74OriginalAvailabilityInventory497
import Yulang.GeneralDeclarativeI65I74OriginalCenterConflicts497

namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414
open GeneralDeclarations (Declaration)
open GeneralDeclarativeWitnessOrigins350 (Table Attached attach)
open RetainedFull445 (FullProblem)
open CandidateTape485 (visible485 rosterCell485 no_visible_slot_is_lost_in_the_exact_roster485
  OriginalRosterCell485 roster_cell_reads_exactly_its_two_original_slots485)

structure OriginalWhereInventoryRow497 where
  ordinal : Nat
  declaration : Declaration
  availability : List OriginalAvailabilityReceipt497
  mismatch : List OriginalCenterConflict497

def originalWhereInventoryCell497 (p : FullProblem) (t : Table) (i : Nat) :
    Option OriginalWhereInventoryRow497 :=
  (rosterCell485 p i).map fun (o,d) =>
    ⟨o,d,originalAvailabilityAt497 p t i,originalCenterConflictsAt497 p t i⟩

theorem inventory_cell_carries_the_actual_row_and_two_lists497 (p : FullProblem) (t : Table)
    (i : Nat) (row : OriginalWhereInventoryRow497) :
    originalWhereInventoryCell497 p t i = some row ↔
      OriginalRosterCell485 p i (row.ordinal,row.declaration) ∧
      row.availability = originalAvailabilityAt497 p t i ∧
      row.mismatch = originalCenterConflictsAt497 p t i := by
  rw [← roster_cell_reads_exactly_its_two_original_slots485]
  cases found : rosterCell485 p i with
  | none => simp [originalWhereInventoryCell497,found]
  | some cell =>
    rcases cell with ⟨o,d⟩
    rcases row with ⟨ord,decl,availability,mismatch⟩
    simp [originalWhereInventoryCell497,found,OriginalWhereInventoryRow497.mk.injEq,
      and_assoc,eq_comm]

def originalWhereInventoryRows497 (p : FullProblem) (t : Table) :
    List (Option OriginalWhereInventoryRow497) :=
  (List.range (visible485 p).length).map (originalWhereInventoryCell497 p t)

theorem inventory_rows_reflect_original_indices_without_holes497 (p : FullProblem) (t : Table)
    (i : Nat) :
    (∃ row, (originalWhereInventoryRows497 p t)[i]? = some (some row)) ↔
      i < (visible485 p).length := by
  constructor
  · rintro ⟨row,seen⟩
    have bound := (List.getElem?_eq_some_iff.mp seen).1
    simpa [originalWhereInventoryRows497] using bound
  · intro h
    obtain ⟨⟨o,d⟩,orig⟩ := no_visible_slot_is_lost_in_the_exact_roster485 p ⟨i,h⟩
    have read : i < (originalWhereInventoryRows497 p t).length := by
      simpa [originalWhereInventoryRows497] using h
    rw [List.getElem?_eq_getElem read]
    refine ⟨⟨o,d,originalAvailabilityAt497 p t i,originalCenterConflictsAt497 p t i⟩,?_⟩
    simp [originalWhereInventoryRows497,originalWhereInventoryCell497,orig]

theorem exact_inventory_row_reflects_cell497 (p : FullProblem) (t : Table)
    (i : Nat) (row : OriginalWhereInventoryRow497) :
    (originalWhereInventoryRows497 p t)[i]? = some (some row) ↔
      originalWhereInventoryCell497 p t i = some row := by
  constructor
  · intro ran
    obtain ⟨_,h⟩ := List.getElem?_eq_some_iff.mp ran
    simpa only [originalWhereInventoryRows497,List.getElem_map,List.getElem_range] using h
  · intro ran
    have cell := (inventory_cell_carries_the_actual_row_and_two_lists497 ..).mp ran |>.1.1
    have bound := (List.getElem?_eq_some_iff.mp cell).1
    have read : i < (originalWhereInventoryRows497 p t).length := by
      simpa [originalWhereInventoryRows497] using bound
    rw [List.getElem?_eq_getElem read]
    simp [originalWhereInventoryRows497,ran]

inductive OriginalWhereInventory497 where
  | rawRootCycle
  | malformedPhysicalTable
  | inventory (rows : List (Option OriginalWhereInventoryRow497))

def inspectOriginalWhereInventory497 (p : FullProblem) (t : Table) :
    OriginalWhereInventory497 :=
  let s := p.old.state.core.current.ordinary
  if checkRawDemandCycle496 s p.old.root.demand then .rawRootCycle
  else if (attach s t).isSome then .inventory (originalWhereInventoryRows497 p t)
  else .malformedPhysicalTable

theorem actual_raw_root_preempts_the_whole_original_inventory497
    (p : FullProblem) (t : Table) :
    inspectOriginalWhereInventory497 p t = .rawRootCycle ↔ RootCycle p.old.state p.old.root := by
  rw [← check_raw_K2_is_original_RootCycle496 p]
  simp only [inspectOriginalWhereInventory497]
  split <;> rename_i h
  · simp [h]
  · split <;> simp [h]

theorem no_malformed_physical_packet_is_turned_into_a_cell_outcome497
    (p : FullProblem) (t : Table) :
    inspectOriginalWhereInventory497 p t = .malformedPhysicalTable ↔
      ¬ RootCycle p.old.state p.old.root ∧ ¬ Nonempty (Attached p.old.state.core.current.ordinary t) := by
  rw [← check_raw_K2_is_original_RootCycle496 p,← attachment_membership_guard_is_exact496]
  simp only [inspectOriginalWhereInventory497]
  split <;> rename_i h
  · simp [h]
  · split <;> rename_i ht <;> simp [h,ht]

theorem original_inventory_has_its_two_independent_input_gates497 (p : FullProblem) (t : Table)
    (rows : List (Option OriginalWhereInventoryRow497)) :
    inspectOriginalWhereInventory497 p t = .inventory rows ↔
      ¬ RootCycle p.old.state p.old.root ∧
      Nonempty (Attached p.old.state.core.current.ordinary t) ∧ rows = originalWhereInventoryRows497 p t := by
  rw [← check_raw_K2_is_original_RootCycle496 p,← attachment_membership_guard_is_exact496]
  simp only [inspectOriginalWhereInventory497]
  split <;> rename_i h
  · simp [h]
  · split <;> rename_i ht <;> simp [h,ht,eq_comm]

theorem original_inventory_checked_cell_has_two_exact_receipt_families497
    {p : FullProblem} {t : Table} {rows : List (Option OriginalWhereInventoryRow497)}
    (ran : inspectOriginalWhereInventory497 p t = .inventory rows)
    (att : Attached p.old.state.core.current.ordinary t) (i : Nat)
    (row : OriginalWhereInventoryRow497) (found : rows[i]? = some (some row)) :
    OriginalRosterCell485 p i (row.ordinal,row.declaration) ∧
    (∀ r, r ∈ row.availability ↔ OriginalAvailabilityMeaning497 att i r) ∧
    (∀ x, x ∈ row.mismatch ↔ OriginalCenterConflictMeaning497 att i x) := by
  obtain ⟨safe,_,rfl⟩ := (original_inventory_has_its_two_independent_input_gates497 ..).mp ran
  obtain ⟨cell,available,conflict⟩ := (inventory_cell_carries_the_actual_row_and_two_lists497 ..).mp
    ((exact_inventory_row_reflects_cell497 ..).mp found)
  exact ⟨cell,fun r => available ▸ original_availability_enumeration_is_complete_and_exact497 att safe i r,
    fun x => conflict ▸ original_center_conflicts_at_its_real_cell_are_exact497 att i x⟩

end Yulang.GeneralDeclarativeI65.I72.OpenTail414
