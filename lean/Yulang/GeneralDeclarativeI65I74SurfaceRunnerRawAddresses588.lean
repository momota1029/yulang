import Yulang.GeneralDeclarativeI65I74SurfaceRunnerDomain588

/-! An accepted original-source wire carries the complete physical
raw window, not a subset that merely happens to have valid indices. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3
namespace Runner588

open NominalWhere579.Snapshot581.EnumRoster586 RecursivePrincipal582.RootRouting584
open RawHandoff578 (atWrittenRoot)
open InputCoordinates475 (rawAt)

private theorem coordinates_of_actual_stage_are_the_entire_raw_range
    {f : File} {q root : Nat} {c : Call} {p : TypedPrefix} {st : Stage} {packet : Packet}
    (es : ExactStage f q c p st) (problem : packet.problem = atWrittenRoot p st root) :
    st.equationSeeds.map RawEquationSeed.ordinal = List.range (rawAt packet.problem).equations.length := by
  rw [problem]
  change st.equationSeeds.map RawEquationSeed.ordinal = List.range p.equations.length
  have e := congrArg (List.map Prod.snd) es.exactEquationOrder
  simpa [List.map_map,Function.comp_def,List.zipIdx_map_snd,List.range_eq_range'] using e

/-- The executable File arm enforces stronger raw-coordinate data
than the bounds in the independent ReadsProblem predicate. -/
theorem accepted_original_file_wire_reads_every_raw_address_in_order
    {f : File} {q : Nat} {c : Call} {r : SelectedReport} {w : SurfaceWire}
    (sc : SyntaxScope f) (ca : CallAt f q c)
    (gate : checkOriginalFile588 f q (.source r) (.source w) = true) :
    ∃ p, surfaceRunner588.lower f q = some p ∧ SamePacket f q c p ∧
      w.receiverRowOrdinal = 0 ∧ w.rawAddresses = List.range (rawAt p.problem).equations.length ∧
      w.steps = [] := by
  obtain ⟨out,_,lo,same,_,_,_⟩ := checked_original_file_uses_its_exact_lowered_problem sc ca gate
  obtain ⟨⟨root,rn,rt⟩,_⟩ := common_lowered_packet_has_original_root_and_context sc ca lo
  have yes : checkAuthoredFile588 f q r w = true := by
    unfold checkOriginalFile588 at gate
    rw [lo] at gate
    simpa [check,surfaceRunner588,same.1,same.2.1] using gate
  have atC : atStmt f q = some (.invocation c) := ca
  cases item : c.item.value with
  | variant name tag =>
    have e : checkEnumPositiveWire588 f q r w = true := by
      simpa [checkAuthoredFile588,atC,item] using yes
    obtain ⟨p,run⟩ := (enum_wire_gate_exact_all_finite_fields f q r w).mp e
    have wire := made_enum_wire_reads_original_selected_problem sc ca rt item run
    have low := enum_packet_is_the_common_lowered_packet sc ca rt wire
    obtain ⟨_,_,_,_,_,_,_,_,es,_,_,prob,hp,_,_,_,_,_,recv,raw,_,steps,_⟩ := wire
    exact ⟨p,low,hp,recv,raw.trans (coordinates_of_actual_stage_are_the_entire_raw_range es prob),steps⟩
  | recCall name arg =>
    have e : checkRecursivePositiveWire f q r w = true := by
      simpa [checkAuthoredFile588,atC,item] using yes
    obtain ⟨p,run⟩ := (recursive_wire_checker_reads_all_and_only_made_fields f q r w).mp e
    have wire := made_recursive_positive_packet_reads_its_original_source sc ca rt item run
    have low := recursive_packet_is_the_common_lowered_packet sc ca rt wire
    obtain ⟨_,_,_,_,_,_,_,_,es,_,_,prob,hp,_,_,_,_,_,recv,raw,steps⟩ := wire
    exact ⟨p,low,hp,recv,raw.trans (coordinates_of_actual_stage_are_the_entire_raw_range es prob),steps⟩

end Runner588
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3
