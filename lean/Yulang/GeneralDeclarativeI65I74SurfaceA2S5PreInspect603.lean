import Yulang.GeneralDeclarativeI65I74SurfaceA2S5RootBoundary603
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5FieldValue603
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5OriginalActual602

/-! One file-first boundary for the next stage: the unique ordinary
root, written requirements, and the actual stamped item all refer to
one prepared source occurrence. No inspected endpoint is assumed or
claimed by this pre-inspection lemma. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5
open S1 S1.File596
open SurfaceA1Goal570 (itemType returned labelKey)

def hasOriginalItemLayout (b : ByteArray) (q : Nat) (p : S4.Prepared) : Prop :=
  match p.scheme.item with
  | .named _ _ _ => readOriginalRecursiveLayout b q = none
  | .recursive i r => readOriginalRecursiveLayout b q = some (r,.aliased i q) ∧
      (p.leastModel (itemType q)).1 =
        (FieldLayout.aliased i q).packed (labelKey r.field) (S4.bottomParams (returned i)).1

structure PreInspectionSource (b : ByteArray) (f : File) (q : Nat) (c : Call)
    (p : S4.Prepared) (seat : Seat) (row : S3.TypedRow) : Prop where
  prepared : S4.prepareOriginal b q = some p
  exactRoster : ExactOriginalRoster b f q c p [seat]
  root : OriginalOrdinaryRoot b f q c seat row
  sameTypedRow : p.declarations[seat.ordinal]? = some row
  item : hasOriginalItemLayout b q p

theorem scoped_original_unique_root_supplies_one_preinspection_source
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {seat : Seat} {row : S3.TypedRow}
    (auth : AuthoredFile b f) (call : CallAt f q c)
    (result : readUniqueRootOriginal b q = some (seat,row)) :
    ∃ p, rosterOriginal b q = some (p,[seat]) ∧ PreInspectionSource b f q c p seat row := by
  obtain ⟨p,run,ex⟩ := S4.one_original_input_prepares_all_four_stages_without_selection auth call
  have directCall : atStmt f q = some (.call c) := call
  have roster : rosterOriginal b q = some (p,collect f c p.declarations) := by
    simp [rosterOriginal,run,ex.fromSource.1,directCall]
  have preparedRoster : ExactOriginalRoster b f q c p (collect f c p.declarations) :=
    ⟨ex,successful_exact_preparation_exposes_known_list_lower run ex,
      computed_roster_iff_direct_written_seat auth.2.1 ex.declarations,
      exact_typed_table_produces_strictly_ordered_physical_seats ex.declarations⟩
  have root := successful_original_unique_root_has_exact_written_child_boundary auth call result
  have single := (exact_roster_is_singleton_iff_unique_authored_seat preparedRoster seat).mpr root.only
  have one : rosterOriginal b q = some (p,[seat]) := by simpa only [single] using roster
  have read := (unique_ordinary_root_read_iff_authored_election_and_payload auth call).mp result
  have same : p.declarations[seat.ordinal]? = some row := by
    simpa [readSeatOriginal,one] using read.2
  refine ⟨p,one,⟨run,single ▸ preparedRoster,root,same,?_⟩⟩
  cases selection : p.scheme.item with
  | named n owner tag =>
    simpa only [hasOriginalItemLayout,selection] using
      authored_named_item_cannot_borrow_a_recursive_item_layout run selection
  | recursive i r =>
    simpa only [hasOriginalItemLayout,selection] using
      authored_recursive_call_supplies_its_stamped_actual_item auth call run selection


theorem checked_singleton_original_roster_supplies_preinspection_source
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {seat : Seat}
    (auth : AuthoredFile b f) (call : CallAt f q c)
    (accepted : checkOriginalRoster b q [seat] = true) :
    ∃ p row, readUniqueRootOriginal b q = some (seat,row) ∧
      PreInspectionSource b f q c p seat row := by
  have full := (original_file_roster_checker_iff_authored_membership_and_order auth call [seat]).mp accepted
  have direct := (full.1 seat).mp (by simp)
  obtain ⟨row,read,_⟩ := every_actual_eligible_seat_reads_its_exact_typed_source_payload auth call direct
  have unique : UniqueWrittenSeat f c seat := ⟨direct,fun t h => by simpa using (full.1 t).mpr h⟩
  have got := (unique_ordinary_root_read_iff_authored_election_and_payload auth call).mpr ⟨unique,read⟩
  obtain ⟨p,_,receipt⟩ := scoped_original_unique_root_supplies_one_preinspection_source auth call got
  exact ⟨p,row,got,receipt⟩

namespace Examples
open SurfaceA2Goal594.Actual

theorem actual_spare_positive_applies_the_combined_preinspection_source :
    ∃ p row, readUniqueRootOriginal spareAbsent602.text.toByteArray 12 = some (mainSeat,row) ∧
      PreInspectionSource spareAbsent602.text.toByteArray spareAbsent602 12 seedCall p mainSeat row :=
  checked_singleton_original_roster_supplies_preinspection_source
    (authored_scope_has_exact_range SurfaceA2Goal594.I116.Examples.spare_controls_well_scoped.1)
    (show CallAt spareAbsent602 12 seedCall from rfl)
    original_spare_controls_select_only_applicable_roles.1

end Examples

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5
