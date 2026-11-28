import Yulang.GeneralDeclarativeI65I74OriginalWhereInventory497
import Yulang.GeneralDeclarativeI65I74OriginalWhereMeaning496

namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414
open GeneralDeclarativeI65 (DeepHead)
open GeneralDeclarativeEmissionForest322 (Placement)
open GeneralDeclarativeWitnessOrigins350 (Table Attached)
open CommonRoleOutermostResolver (All₂)
open RetainedFull445 (FullProblem)
open CandidateTape485 (OriginalRosterCell485)

theorem original_availability_keeps_a_matching_head_at_its_own_cell497
    {p : FullProblem} {t : Table} {i : Nat} {r : OriginalAvailabilityReceipt497}
    (att : Attached p.old.state.core.current.ordinary t)
    (haveReceipt : OriginalAvailabilityMeaning497 att i r) (placement : Placement) :
    ∃ f, OriginalWhereFrame496 p r.span r.claim f ∧
      OriginalRosterCell485 p i (r.claim.ordinal,f.decl) := by
  obtain ⟨idx,_,rel⟩ := haveReceipt
  have prepared : originalPreparedWhere496 att r.span r.claim := by
    rcases r with ⟨a,c,state,key⟩
    cases state <;> exact rel.1
  obtain ⟨f,frame⟩ := original_prepared_where_has_the_actual_frame496 prepared placement
  exact ⟨f,frame,idx ▸ frame.1⟩

theorem a_fitting_original_cell_cannot_have_availability_and_positive_mismatch497
    {p : FullProblem} {t : Table} {i : Nat} {r : OriginalAvailabilityReceipt497}
    {x : OriginalCenterConflict497} (att : Attached p.old.state.core.current.ordinary t)
    (placement : Placement) (m : I72.Model) (fit : Fits p.old.state m)
    (available : OriginalAvailabilityMeaning497 att i r)
    (mismatch : OriginalCenterConflictMeaning497 att i x) : False := by
  obtain ⟨f,frame,atI⟩ := original_availability_keeps_a_matching_head_at_its_own_cell497
    att available placement
  obtain ⟨d,cell,no⟩ := original_center_conflict_really_excludes_its_own_declaration497 att
    ((original_center_conflicts_at_its_real_cell_are_exact497 att ..).mpr mismatch)
  have eq : f.decl = d := Option.some.inj (atI.1.symm.trans cell.1)
  exact no m fit f.input (eq ▸ frame.2.2.2.1)

theorem checked_inventory_cells_cannot_mix_availability_and_mismatch_in_a_fit497
    {p : FullProblem} {t : Table} {rows : List (Option OriginalWhereInventoryRow497)}
    (ran : inspectOriginalWhereInventory497 p t = .inventory rows)
    (att : Attached p.old.state.core.current.ordinary t) (placement : Placement)
    (m : I72.Model) (fit : Fits p.old.state m) (i : Nat)
    (row : OriginalWhereInventoryRow497) (found : rows[i]? = some (some row)) :
    row.availability = [] ∨ row.mismatch = [] := by
  have tested := original_inventory_checked_cell_has_two_exact_receipt_families497
    ran att i row found
  cases available : row.availability with
  | nil => exact .inl rfl
  | cons r rs =>
    cases mismatch : row.mismatch with
    | nil => exact .inr rfl
    | cons x xs =>
      have a := (tested.2.1 r).mp (available ▸ (show r ∈ r :: rs from List.mem_cons_self))
      have b := (tested.2.2 x).mp (mismatch ▸ (show x ∈ x :: xs from List.mem_cons_self))
      exact False.elim (a_fitting_original_cell_cannot_have_availability_and_positive_mismatch497
        att placement m fit a b)

theorem scanned_actual_root_is_the_old_zero_write_rejection497
    {p : FullProblem} {t : Table}
    (ran : inspectOriginalWhereInventory497 p t = .rawRootCycle) :
    ClassifiedAs p.old.state p.old.root ⟨.rejected,.rejected,[]⟩ :=
  ⟨none,.rootK2 ((actual_raw_root_preempts_the_whole_original_inventory497 ..).mp ran),
    .rejected,rfl⟩

end Yulang.GeneralDeclarativeI65.I72.OpenTail414
