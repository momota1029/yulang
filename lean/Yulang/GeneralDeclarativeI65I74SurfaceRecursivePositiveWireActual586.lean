import Yulang.GeneralDeclarativeI65I74SurfaceRecursivePositiveWire586
import Yulang.GeneralDeclarativeI65I74SurfaceRecursivePositiveWirePremise585

/-! Apply the completed checker to the actual recursive sources and
keep the deliberate no-positive boundary separate from rejection. -/
set_option maxRecDepth 14000
set_option maxHeartbeats 14000000
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
namespace RootRouting584
open S3 SurfaceA1Goal570.Positive Positive575 Keep575 Third575

theorem no_independent_recursive_selection_means_no_made_positive_wire
    {f : File} {q root : Nat} {c : Call} {rn n : String} {arg : Nat}
    (sc : SyntaxScope f) (ca : CallAt f q c) (rt : RootRole f c root rn)
    (item : c.item.value = .recCall n arg)
    (absent : ∀ sel, ¬ Selects f c sel) :
    makeRecursivePositiveWire f q = none := by
  cases ran : makeRecursivePositiveWire f q with
  | none => rfl
  | some tup =>
    obtain ⟨packet,rep,wire⟩ := tup
    obtain ⟨_,_,_,_,j,_,_,_,_,_,_,_,_,original,_,_,_,_,_,_,_⟩ :=
      made_recursive_positive_packet_reads_its_original_source sc ca rt item ran
    exact False.elim (absent ⟨j,none⟩ original.1)

theorem kept_body_and_wire_are_made_and_checked_by_the_actual_composition :
    ∃ packet report wire,
      makeRecursivePositiveWire captureFile 10 = some (packet,report,wire) ∧
      report.dictionary = captureDictionary ∧
      checkRecursivePositiveWire captureFile 10 report wire = true ∧
      ExactRecursivePositiveWire captureFile 10 captureCall 7 packet report wire := by
  obtain ⟨sc,ca,role,item,dict⟩ := actual_keep_supplies_the_entire_new_positive_wire_premise
  obtain ⟨packet,report,wire,ran,d,yes⟩ :=
    every_independent_positive_recursive_dictionary_is_made_and_checked sc ca role item dict
  exact ⟨packet,report,wire,ran,d,yes,
    made_recursive_positive_packet_reads_its_original_source sc ca role item ran⟩

theorem actual_recursive_showPack_cannot_make_or_check_a_positive_wire :
    makeRecursivePositiveWire thirdFile 10 = none ∧
      ∀ rep w, checkRecursivePositiveWire thirdFile 10 rep w = false := by
  obtain ⟨sc,ca,_,_⟩ := actual_show_pack_supplies_all_regular_input_premises
  have no := no_independent_recursive_selection_means_no_made_positive_wire
    sc ca (show RootRole thirdFile thirdCall 5 "ShowPack" from rfl)
    (show thirdCall.item.value = .recCall "loop" 0 from rfl)
    the_same_S2_prefix_needs_no_positive_source_selection
  exact ⟨no,fun rep w => by rw [checkRecursivePositiveWire,no]⟩

theorem changed_full_recursive_report_or_wire_fails_same_source_gate
    {f : File} {q : Nat} {packet : Packet} {rep rp : SelectedReport} {w wp : SurfaceWire}
    (made : makeRecursivePositiveWire f q = some (packet,rep,w))
    (changed : rp ≠ rep ∨ wp ≠ w) :
    checkRecursivePositiveWire f q rp wp = false := by
  cases got : checkRecursivePositiveWire f q rp wp with
  | false => rfl
  | true =>
    obtain ⟨packet',new⟩ := (recursive_wire_checker_reads_all_and_only_made_fields f q rp wp).mp got
    have tuple := Option.some.inj (new.symm.trans made)
    exact False.elim (changed.elim
      (fun no => no (congrArg (fun (x : WirePacket) => x.2.1) tuple))
      (fun no => no (congrArg (fun (x : WirePacket) => x.2.2) tuple)))

theorem actual_keep_mutations_apply_the_now_closed_frozen_contract :
    ∃ (make : File → Nat → Option WirePacket)
      (guard : File → Nat → SelectedReport → SurfaceWire → Bool)
      (packet : Packet) (report : SelectedReport) (wire : SurfaceWire),
      make captureFile 10 = some (packet,report,wire) ∧
      guard captureFile 10 report wire = true ∧
      guard captureFile 10 { report with writes := [(99,⟨1,2⟩)] } wire = false ∧
      guard captureFile 10 report { wire with steps := [(0,0)] } = false :=
  actual_keep_frozen_gate_refuses_a_spurious_write_or_trace_step unchanged_scoped_recursive_positive_wire_goal_holds

end RootRouting584
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
