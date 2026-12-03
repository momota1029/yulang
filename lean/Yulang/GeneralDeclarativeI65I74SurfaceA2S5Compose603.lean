import Yulang.GeneralDeclarativeI65I74SurfaceA2S5Roster603
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5Ingress602
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5Check602
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5Diagnostic602

/-! The unchanged C602 contract, with only the two authored premises.
No where witness, candidate list, chosen model, or Packet is assumed. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5
open SurfaceA2Goal594
open S1 S1.File596

theorem unchanged_scoped_s5_original_list_roster_holds :
    ScopedS5OriginalListRoster602 := by
  intro b f q c authored call
  obtain ⟨p,run,exactPrep⟩ := S4.one_original_input_prepares_all_four_stages_without_selection authored call
  have exactFile := exactPrep.fromSource.1
  have fromSource : rosterOriginal b q = some (p,collect f c p.declarations) := by
    change atStmt f q = some (.call c) at call
    simp [rosterOriginal,run,exactFile,call]
  exact ⟨p,collect f c p.declarations,fromSource,exactPrep,
    successful_exact_preparation_exposes_known_list_lower run exactPrep,
    computed_roster_iff_direct_written_seat authored.2.1 exactPrep.declarations,
    exact_typed_table_produces_strictly_ordered_physical_seats exactPrep.declarations⟩

theorem original_file_roster_checker_iff_authored_membership_and_order
    {b : ByteArray} {f : File} {q : Nat} {c : Call}
    (authored : AuthoredFile b f) (call : CallAt f q c) (claim : List Seat) :
    checkOriginalRoster b q claim = true ↔
      (∀ s, s ∈ claim ↔ WrittenListSeat f c s) ∧
      claim.Pairwise (fun a b => a.ordinal < b.ordinal) :=
  checked_roster_iff_direct_membership_and_order_under_frozen_goal
    unchanged_scoped_s5_original_list_roster_holds authored call claim

theorem authored_original_produces_an_exact_root_roster_diagnostic
    {b : ByteArray} {f : File} {q : Nat} {c : Call}
    (authored : AuthoredFile b f) (call : CallAt f q c) :
    ∃ p seats, rosterOriginal b q = some (p,seats) ∧
      ExactOriginalRoster b f q c p seats ∧ ExactDiagnostic seats (diagnose seats) := by
  obtain ⟨p,seats,run,roster⟩ := unchanged_scoped_s5_original_list_roster_holds b f q c authored call
  exact ⟨p,seats,run,roster,root_diagnostic_keeps_real_overlap_or_distinct_role roster.physicalOrder⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5
