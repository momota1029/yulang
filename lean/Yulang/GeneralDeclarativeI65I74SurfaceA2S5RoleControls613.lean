import Yulang.GeneralDeclarativeI65I74SurfaceA2S5RoleBytes613
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5OnePrepExamples612
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5OriginalActual602

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.RoleScan613
open SurfaceA2Goal594 S1 S1.File596 S4 S5 Routed611 OnePrep612

theorem genuine_empty_and_competing_rosters_cannot_supply_an_indexed_entry
    {b : ByteArray} {q : Nat} {p : Prepared} {ss : List Seat}
    (h : rosterOriginal b q = some (p,ss))
    (notOne : ∀ s, ss ≠ [s]) : readIndexedEntry b q = none := by
  cases ss with
  | nil => simp [readIndexedEntry,h]
  | cons s rest =>
    cases rest with
    | nil => exact False.elim (notOne s rfl)
    | cons other tail => simp [readIndexedEntry,h]

theorem actual_implementation_ambiguity_is_not_deduplicated_into_acceptance :
    orderedRoleOwners [S5.Examples.mainSeat,S5.Examples.otherLabelSeat] = [4] ∧
      readIndexedEntry S5.Examples.sameRole.text.toByteArray 12 = none ∧
      readIndexedEntry S5.Examples.spareList602.text.toByteArray 13 = none := by
  have a := S5.Examples.original_same_role_rivals_cannot_be_shortened_to_one_seat.1
  have b := S5.Examples.original_spare_controls_select_only_applicable_roles.2.2
  obtain ⟨_,runA⟩ := roster_file_checker_requires_the_exact_ordered_computation.mp a
  obtain ⟨_,runB⟩ := roster_file_checker_requires_the_exact_ordered_computation.mp b
  exact ⟨rfl,genuine_empty_and_competing_rosters_cannot_supply_an_indexed_entry runA (by simp),
    genuine_empty_and_competing_rosters_cannot_supply_an_indexed_entry runB (by simp)⟩

private theorem actual_single_seat_supplies_indexed_entry {b : ByteArray} {q : Nat} {s : Seat}
    (good : checkOriginalRoster b q [s] = true) :
    ∃ e, readIndexedEntry b q = some e ∧ e.entry.root = s := by
  obtain ⟨p,run⟩ := roster_file_checker_requires_the_exact_ordered_computation.mp good
  obtain ⟨_,c,call,_⟩ := actual_roster_recovers_authored_file_call_and_exactness run
  obtain ⟨r,atRole,_⟩ := one_actual_implementation_has_exactly_its_one_original_role run call
  change atStmt p.origins.file q = some (.call c) at call
  exact ⟨⟨⟨p,s,c⟩,r⟩,by simp [readIndexedEntry,run,call,atRole],rfl⟩

theorem actual_spares_without_a_matching_head_do_not_block_the_written_role :
    (∃ e, readIndexedEntry S5.Examples.spareAbsent602.text.toByteArray 12 = some e ∧
      e.entry.root = S5.Examples.mainSeat) ∧
    (∃ e, readIndexedEntry S5.Examples.spareRigid602.text.toByteArray 13 = some e ∧
      e.entry.root = S5.Examples.mainSeat) :=
  ⟨actual_single_seat_supplies_indexed_entry S5.Examples.original_spare_controls_select_only_applicable_roles.1,
    actual_single_seat_supplies_indexed_entry S5.Examples.original_spare_controls_select_only_applicable_roles.2.1⟩

theorem indexed_physical_gate_certifies_real_one_and_two_write_originals :
    (∃ r w, checkPhysicalIndexed Childless.Examples.actualDirect609.text.toByteArray 4 r w = true) ∧
    (∃ r w, checkPhysicalIndexed SurfaceA2Goal594.Actual.positive.text.toByteArray 11 r w = true) := by
  obtain ⟨_,⟨r,w,one⟩,⟨r',w',two⟩,_⟩ :=
    OnePrep612.Examples.once_prepared_proof_applies_to_actual_zero_one_and_two_write_originals
  exact ⟨⟨r,w,(indexed_physical_check_accepts_exactly_the_same_claims ..).trans one⟩,
    ⟨r',w',(indexed_physical_check_accepts_exactly_the_same_claims ..).trans two⟩⟩

theorem indexed_physical_and_legacy_gates_still_refuse_a_report_transplant
    {b : ByteArray} {q q' : Nat} {r : Report} {w w' : I116.FileWire}
    (different : q ≠ q') :
    (checkPhysicalIndexed b q r w = true → checkPhysicalIndexed b q' r w' = false) ∧
      (checkLegacyIndexed b q r w = true → checkLegacyIndexed b q' r w' = false) := by
  simp only [indexed_physical_check_accepts_exactly_the_same_claims,
    indexed_legacy_check_accepts_exactly_the_same_claims]
  exact ⟨once_prepared_physical_refuses_report_only_transfer_at_a_second_occurrence different,
    once_prepared_legacy_also_refuses_report_only_transfer_at_a_second_occurrence different⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.RoleScan613
