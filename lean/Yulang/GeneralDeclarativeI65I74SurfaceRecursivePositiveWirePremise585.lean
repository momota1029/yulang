import Yulang.GeneralDeclarativeI65I74SurfaceRecursivePositiveWireGoal585
import Yulang.GeneralDeclarativeI65I74SurfaceSolvedRootRoutingRivals584

/-! Freeze-time contract applications. A genuine Keep source meets all
simultaneous positive premises, and its returned wire is meaningful.
ShowPack meets the exact same raw source scope; the proved C585 reached
outcome cannot be made into a positive packet by this frozen contract. -/
set_option maxRecDepth 22000
set_option maxHeartbeats 18000000
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
namespace RootRouting584

open SurfaceA1Goal570.Positive Positive575 Keep575 Third575

theorem actual_keep_supplies_the_entire_new_positive_wire_premise :
    SyntaxScope captureFile ∧ CallAt captureFile 10 captureCall ∧ RootRole captureFile captureCall 7 "Keep" ∧
      captureCall.item.value = .recCall "loop" 0 ∧
      SelectsDictionary captureFile captureCall captureDictionary :=
  ⟨capture_scope,capture_call,rfl,rfl,capture_same_dictionary⟩

theorem actual_keep_applies_the_whole_frozen_body_wire_contract
    (goal : ScopedRecursivePositiveWireGoal585) :
    ∃ (make : File → Nat → Option WirePacket)
      (guard : File → Nat → SelectedReport → SurfaceWire → Bool)
      (packet : Packet) (report : SelectedReport) (wire : SurfaceWire),
      make captureFile 10 = some (packet,report,wire) ∧
      report.dictionary = captureDictionary ∧ guard captureFile 10 report wire = true ∧
      ExactRecursivePositiveWire captureFile 10 captureCall 7 packet report wire := by
  obtain ⟨make,guard,sound,complete,_⟩ := goal
  obtain ⟨sc,ca,role,item,dict⟩ := actual_keep_supplies_the_entire_new_positive_wire_premise
  obtain ⟨packet,report,wire,ran,d,yes⟩ :=
    complete _ _ _ _ _ _ _ _ sc ca role item dict
  exact ⟨make,guard,packet,report,wire,ran,d,yes,sound _ _ _ _ _ _ _ sc ca role item _ _ _ ran⟩

theorem a_source_guard_cannot_accept_a_different_report_on_the_same_made_source
    {make : File → Nat → Option WirePacket}
    {guard : File → Nat → SelectedReport → SurfaceWire → Bool}
    (exactGuard : ∀ f q report wire, guard f q report wire = true ↔
      ∃ packet, make f q = some (packet,report,wire))
    {f q packet report wire changed}
    (made : make f q = some (packet,report,wire)) (different : changed ≠ report) :
    guard f q changed wire = false := by
  cases h : guard f q changed wire
  · rfl
  · obtain ⟨other,eq⟩ := (exactGuard f q changed wire).mp h
    have same := congrArg (fun (w : WirePacket) => w.2.1) (Option.some.inj (eq.symm.trans made))
    exact False.elim (different same)


theorem actual_keep_frozen_gate_refuses_a_spurious_write_or_trace_step
    (goal : ScopedRecursivePositiveWireGoal585) :
    ∃ (make : File → Nat → Option WirePacket)
      (guard : File → Nat → SelectedReport → SurfaceWire → Bool)
      (packet : Packet) (report : SelectedReport) (wire : SurfaceWire),
      make captureFile 10 = some (packet,report,wire) ∧
      guard captureFile 10 report wire = true ∧
      guard captureFile 10 { report with writes := [(99,⟨1,2⟩)] } wire = false ∧
      guard captureFile 10 report { wire with steps := [(0,0)] } = false := by
  obtain ⟨make,guard,sound,complete,guardExact⟩ := goal
  obtain ⟨sc,ca,role,item,dict⟩ := actual_keep_supplies_the_entire_new_positive_wire_premise
  obtain ⟨packet,report,wire,ran,_,yes⟩ := complete _ _ _ _ _ _ _ _ sc ca role item dict
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,independent,_,_,_,_,_,_,noSteps⟩ :=
    sound _ _ _ _ _ _ _ sc ca role item packet report wire ran
  have noWrites : report.writes = [] := independent.2.2.2.2.1
  refine ⟨make,guard,packet,report,wire,ran,yes,?_,?_⟩
  · apply a_source_guard_cannot_accept_a_different_report_on_the_same_made_source guardExact ran
    intro eq
    have contradictionWrites := (congrArg SelectedReport.writes eq).trans noWrites
    contradiction
  · cases h : guard captureFile 10 report { wire with steps := [(0,0)] }
    · rfl
    · obtain ⟨candidate,eq⟩ := (guardExact _ _ _ _).mp h
      have e := congrArg (fun (x : WirePacket) => x.2.2.steps) (Option.some.inj (eq.symm.trans ran))
      have contradictionSteps := e.trans noSteps
      contradiction

theorem actual_showPack_cannot_receive_any_positive_made_packet
    (goal : ScopedRecursivePositiveWireGoal585) :
    ∃ (make : File → Nat → Option WirePacket)
      (guard : File → Nat → SelectedReport → SurfaceWire → Bool),
      make thirdFile 10 = none ∧ ∀ report wire, guard thirdFile 10 report wire = false := by
  obtain ⟨make,guard,sound,_,guardExact⟩ := goal
  obtain ⟨sc,ca,_,_⟩ := actual_show_pack_supplies_all_regular_input_premises
  have rooted : RootRole thirdFile thirdCall 5 "ShowPack" := rfl
  have item : thirdCall.item.value = .recCall "loop" 0 := rfl
  have none : make thirdFile 10 = none := by
    cases test : make thirdFile 10 with
    | none => rfl
    | some tuple =>
      obtain ⟨packet,report,wire⟩ := tuple
      obtain ⟨_,_,_,_,j,_,_,_,_,_,_,_,_,authored,_,_,_,_,_,_,_⟩ :=
        sound _ _ _ _ _ _ _ sc ca rooted item packet report wire test
      exact False.elim (the_same_S2_prefix_needs_no_positive_source_selection _ authored.1)
  refine ⟨make,guard,none,?_⟩
  intro report wire
  cases g : guard thirdFile 10 report wire
  · rfl
  · obtain ⟨packet,found⟩ := (guardExact _ _ _ _).mp g
    rw [none] at found
    contradiction

end RootRouting584
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
