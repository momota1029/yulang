import Yulang.GeneralDeclarativeI65I74SurfaceSelectedLinkReceipt592
import Yulang.GeneralDeclarativeI65I74SurfaceLinkFieldCheck592
import Yulang.GeneralDeclarativeI65I74SurfaceSelectedTapeReads591

/-! One actual emitted tape supplies original token reads and lexical
links for the accepted positive report. The typing, static stage and
link certificate refer to this very same source and tape. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1
namespace Lexical592

open S2 S2.S3 S2.S3.Acceptance589 S2.S3.Runner588 Provenance591

structure OriginalPositiveLinkReplay (f : File) (q : Nat) (r : SelectedReport)
    (c : Call) (t : Tape) (p : TypedPrefix) (st : Stage) (role : Nat) (name : String) : Prop where
  originalCall : CallAt f q c
  originalMethod : RootRole f c role name
  tapeOut : Emit574.emit f q = some t
  exactTape : ExactTape f q c t
  linksChecked : checkLinkField f t = true
  typed : Lower576.lower t = some p
  exactPrefix : ExactPrefix f q c t p
  typedRoot : p.call.rootRole = some (role,name)
  lowered : Lower578.lower t = some st
  exactStage : ExactStage f q c p st
  bytes : ReportTapeReads t q r
  selectionUses : SelectedLinkReceipt t q st r p.call.item role

theorem original_positive_file_gate_supplies_the_joint_lexical_replay
    {f : File} {q : Nat} {r : SelectedReport} {w : SurfaceWire}
    (ok : checkOriginalFile588 f q (.source r) (.source w) = true) :
    ∃ c t p st role name, OriginalPositiveLinkReplay f q r c t p st role name := by
  have evidence := (original_file_gate_iff_written_file_reference ..).mp ok
  have bytes := written_reference_exposes_exact_byte_receipt evidence
  obtain ⟨sc,c,s,role,name,d,ca,root,loc,report,marks,wire⟩ := evidence
  let t := Emit574.emittedTape f q
  have tape : ExactTape f q c t := Emit574.executable_tape_has_every_original_field sc ca
  obtain ⟨p,st,typed,ep,lower,stage⟩ := Lower578.exact_lower_of_source sc ca tape
  exact ⟨c,t,p,st,role,name,ca,root,rfl,tape,authentic_tape_passes_the_link_field_check tape,
    typed,ep,(ep.exactOccurrence.uniqueRootRole role name).mpr root,lower,stage,
    byte_receipt_reads_the_same_original_tape_children tape bytes,
    exact_positive_choice_matches_all_its_original_links sc ca tape ep stage root loc report⟩

end Lexical592
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1
