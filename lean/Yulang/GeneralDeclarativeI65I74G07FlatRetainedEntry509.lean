import Yulang.GeneralDeclarativeI65I74G07FlatSelectedCodec509

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)

def decodeScopedWire509 : G07Report508 → G07Wire508 → Option ScopedWire509
  | .rawRoot,w => some (.rawOrValue w)
  | .values ..,w => some (.rawOrValue w)
  | .selected k _ _ _ _,w => (decodeSelectedPackets509 k w).map .selected

/-- The old Nat fields encode the new, scoped selection protocol.
This still relies on the independently provided actual event table;
it is not installed as the default resolver. -/
def checkFlatRetained509 {p : FullProblem} (s : SourceLedger502 p) (read : ReadActualEvents509 p) :
    Sum Flat481.FlatReport G07Report508 → Sum Flat481.FlatWitness G07Wire508 → Bool
  | .inl r,.inl w => Flat481.check_full_flat p r w
  | .inr r,.inr w =>
    match decodeScopedWire509 r w with
    | none => false
    | some packet => checkScopedEnvelope509 s read (.inr r) (.inr packet)
  | _,_ => false

theorem flat_retained_wire_keeps_the_old_scoped_result_after_encoding509 {p : FullProblem}
    (s : SourceLedger502 p) (read : ReadActualEvents509 p) (r : G07Report508) (v : ScopedWire509)
    (h : checkScopedEnvelope509 s read (.inr r) (.inr v) = true) :
    ∃ w, checkFlatRetained509 s read (.inr r) (.inr w) = true := by
  cases r with
  | rawRoot =>
    cases v with
    | selected => contradiction
    | rawOrValue w => exact ⟨w,h⟩
  | values =>
    cases v with
    | selected => contradiction
    | rawOrValue w => exact ⟨w,h⟩
  | selected key lo hi u r =>
    cases v with
    | rawOrValue => contradiction
    | selected w =>
      exact ⟨encodeSelectedPackets509 key w,by
        simpa only [checkFlatRetained509,decodeScopedWire509,
          selected_packets_roundtrip_using_only_the_old_three_nat_fields509,Option.map_some] using h⟩

theorem a_flat_retained_wire_has_a_scoped_witness509 {p : FullProblem}
    (s : SourceLedger502 p) (read : ReadActualEvents509 p) (r : G07Report508) (w : G07Wire508)
    (h : checkFlatRetained509 s read (.inr r) (.inr w) = true) :
    ∃ v, checkScopedEnvelope509 s read (.inr r) (.inr v) = true := by
  cases got : decodeScopedWire509 r w with
  | none => simp [checkFlatRetained509,got] at h
  | some v => exact ⟨v,by simpa [checkFlatRetained509,got] using h⟩

theorem exact_three_nat_lists_suffice_for_every_catalogued_retained_report509 {p : FullProblem}
    (s : SourceLedger502 p) (read : ReadActualEvents509 p) (r : G07Report508) :
    (∃ w, checkFlatRetained509 s read (.inr r) (.inr w) = true) ↔ IndependentlyScopedReport509 s read r :=
  (Iff.intro (fun ⟨w,ran⟩ => a_flat_retained_wire_has_a_scoped_witness509 s read r w ran)
    (fun ⟨w,ran⟩ => flat_retained_wire_keeps_the_old_scoped_result_after_encoding509 s read r w ran)).trans
      (scoped_envelope_is_complete_for_independent_addressable_retained_reports509 s read r)

theorem accepted_flat_retained_reports_are_sound_in_the_same_state509 {p : FullProblem}
    (s : SourceLedger502 p) (read : ReadActualEvents509 p) (r : G07Report508) (w : G07Wire508)
    (h : checkFlatRetained509 s read (.inr r) (.inr w) = true) (m : I72.Model)
    (fit : FitsFull p.state m) : ExactResidualEvidence508 p s m r := by
  obtain ⟨v,ok⟩ := a_flat_retained_wire_has_a_scoped_witness509 s read r w h
  exact scoped_envelope_is_sound_in_every_fit_of_the_retained_original_snapshot509 s read r v ok m fit

theorem three_nat_envelope_still_preserves_legacy_and_raw_priority509 {p : FullProblem}
    (s : SourceLedger502 p) (read : ReadActualEvents509 p) :
    (∀ r w, checkFlatRetained509 s read (.inl r) (.inl w) = Flat481.check_full_flat p r w) ∧
    (∀ r g w v, checkFlatRetained509 s read (.inl r) (.inr v) = false ∧
      checkFlatRetained509 s read (.inr g) (.inl w) = false) ∧
    (∀ r w, RootCycle p.old.state p.old.root → r ≠ .rawRoot →
      checkFlatRetained509 s read (.inr r) (.inr w) = false) := by
  refine ⟨fun _ _ => rfl,?_ ,?_⟩
  · intro _ g _ _
    cases g <;> exact ⟨rfl,rfl⟩
  · intro r w cycle other
    cases found : decodeScopedWire509 r w with
    | none => simp [checkFlatRetained509,found]
    | some v =>
      simpa [checkFlatRetained509,found] using
        (scoped_catalogue_envelope_preserves_flat_and_the_original_raw_priority509 s read).2.2 r v cycle other

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
