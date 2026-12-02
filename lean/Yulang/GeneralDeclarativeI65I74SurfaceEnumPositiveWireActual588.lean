import Yulang.GeneralDeclarativeI65I74SurfaceEnumPositiveWire588
import Yulang.GeneralDeclarativeI65I74SurfaceEnumPositiveWirePremise587
import Yulang.GeneralDeclarativeI65I74SurfaceEnumWhereFreeActual587

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.Snapshot581
namespace EnumRoster586
open SurfaceA1Goal570.Positive
open RecursivePrincipal582.RootRouting584 (WirePacket)

theorem changed_enum_report_or_wire_fails_exact_source_gate
    {f : File} {q : Nat} {packet : Packet} {r r' : SelectedReport} {w w' : SurfaceWire}
    (made : makeEnumPositiveWire588 f q = some (packet,r,w))
    (changed : r' ≠ r ∨ w' ≠ w) :
    checkEnumPositiveWire588 f q r' w' = false := by
  cases got : checkEnumPositiveWire588 f q r' w' with
  | false => rfl
  | true =>
    obtain ⟨other,ran⟩ := (enum_wire_gate_exact_all_finite_fields f q r' w').mp got
    have e := Option.some.inj (ran.symm.trans made)
    exact False.elim (changed.elim
      (fun no => no (congrArg (fun (p : WirePacket) => p.2.1) e))
      (fun no => no (congrArg (fun (p : WirePacket) => p.2.2) e)))

theorem actual_seed_enum_packet_is_made_and_checked :
    ∃ p r w, makeEnumPositiveWire588 seedFile 10 = some (p,r,w) ∧ r.dictionary = seedDictionary ∧
      checkEnumPositiveWire588 seedFile 10 r w = true ∧ ExactEnumPositiveWire587 seedFile 10 seedCall 5 p r w := by
  obtain ⟨sc,ca,role,_,enum,_⟩ := seed_full_enum_input_and_positive_selection
  obtain ⟨p,r,w,run,ids,yes⟩ :=
    every_independent_enum_dictionary_is_made_and_checked sc ca role enum seed_same_dictionary
  exact ⟨p,r,w,run,ids,yes,made_enum_wire_reads_original_selected_problem sc ca role enum run⟩

end EnumRoster586
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.Snapshot581
