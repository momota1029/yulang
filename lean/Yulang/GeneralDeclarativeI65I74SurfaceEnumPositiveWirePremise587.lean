import Yulang.GeneralDeclarativeI65I74SurfaceEnumPositiveWireGoal587
import Yulang.GeneralDeclarativeI65I74SurfaceEnumRootRosterPremise586

/-! The genuine authored seed gives a nonempty child dictionary and
satisfies every caller premise of the newly frozen stage. Only its
implementation is hypothetical in the typed application below. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.Snapshot581
namespace EnumRoster586
open SurfaceA1Goal570.Positive
open RecursivePrincipal582.RootRouting584 (WirePacket)

theorem seed_applies_the_complete_frozen_enum_wire_goal
    (g : ScopedEnumPositiveWireGoal587) :
    ∃ (make : File → Nat → Option WirePacket)
      (guard : File → Nat → SelectedReport → SurfaceWire → Bool)
      (packet : Packet) (report : SelectedReport) (wire : SurfaceWire),
      make seedFile 10 = some (packet,report,wire) ∧ report.dictionary = seedDictionary ∧
      guard seedFile 10 report wire = true ∧
      ExactEnumPositiveWire587 seedFile 10 seedCall 5 packet report wire := by
  obtain ⟨make,guard,sound,complete,_⟩ := g
  obtain ⟨sc,ca,role,_,enum,_⟩ := seed_full_enum_input_and_positive_selection
  obtain ⟨packet,report,wire,run,d,ok⟩ := complete _ _ _ _ _ _ _ _ sc ca role enum seed_same_dictionary
  exact ⟨make,guard,packet,report,wire,run,d,ok,sound _ _ _ _ _ _ _ sc ca role enum _ _ _ run⟩

theorem duplicate_cannot_supply_a_positive_packet_under_frozen_enum_wire_goal
    (g : ScopedEnumPositiveWireGoal587) :
    ∃ (make : File → Nat → Option WirePacket)
      (guard : File → Nat → SelectedReport → SurfaceWire → Bool),
      make Boundary577.duplicateFile 11 = none ∧ ∀ rep wire, guard Boundary577.duplicateFile 11 rep wire = false := by
  obtain ⟨make,guard,sound,_,guardEq⟩ := g
  have no : make Boundary577.duplicateFile 11 = none := by
    cases e : make Boundary577.duplicateFile 11 with
    | none => rfl
    | some pack =>
      obtain ⟨p,r,w⟩ := pack
      obtain ⟨sc,ca,role,_,enum⟩ := duplicate_full_enum_input
      obtain ⟨_,_,_,_,sel,_,_,_,_,_,_,_,_,exact,_⟩ :=
        sound _ _ _ _ _ _ _ sc ca role enum _ _ _ e
      exact False.elim (duplicate_original_child_prevents_a_positive_source_election sel exact.1)
  refine ⟨make,guard,no,?_⟩
  intro r w
  cases yes : guard Boundary577.duplicateFile 11 r w with
  | false => rfl
  | true =>
    obtain ⟨p,run⟩ := (guardEq Boundary577.duplicateFile 11 r w).mp yes
    rw [no] at run
    contradiction

end EnumRoster586
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.Snapshot581
