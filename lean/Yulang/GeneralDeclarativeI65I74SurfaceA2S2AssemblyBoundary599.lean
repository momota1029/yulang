import Yulang.GeneralDeclarativeI65I74SurfaceA2S2Certificate599

/-! Project the unchanged I-116 final boundary to the independently
certified pre-write S2 fields. Nothing here supplies a future table. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S2

open SurfaceA2Goal594
open InputCoordinates475 (rawAt)
open S1.File596

/-- The existing final goal's SourcePacket spells out only membership
for interval rows. We do not strengthen it to an equality of order. -/
theorem future_source_packet_agrees_with_s2_equations_and_interval_membership
    {f : File} {q : Nat} {c : Call} {ordinaryInput : Prefix} {packet : Packet}
    (exactPrefix : ExactPrefix f q c ordinaryInput) (source : I116.SourcePacket f q c packet) :
    (rawAt packet.problem).equations = ordinaryInput.equations ∧
      (∀ pair, pair ∈ (rawAt packet.problem).normal.intervals ↔ pair ∈ ordinaryInput.edges) ∧
      (rawAt packet.problem).normal.ordinary = [] := by
  obtain ⟨_,_,_,_,_,_,_,_,ordinary,raw,intervals⟩ := source
  exact ⟨raw.trans exactPrefix.2.2.1.symm,
    fun edge => (intervals edge).trans ((exactPrefix.2.2.2.2.1 edge).symm),ordinary⟩

theorem future_source_packet_cannot_place_reserved_output_in_prewriting_raw_constraints
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {ordinaryInput : Prefix} {packet : Packet}
    (auth : AuthoredFile b f) (call : CallAt f q c)
    (exactPrefix : ExactPrefix f q c ordinaryInput) (source : I116.SourcePacket f q c packet)
    {res : Reservation} (mem : res ∈ ordinaryInput.reservations) :
    (∀ e ∈ (rawAt packet.problem).equations, res.id ∉ equationVariables e) ∧
      (∀ e ∈ (rawAt packet.problem).normal.intervals, res.id ≠ e.1 ∧ res.id ≠ e.2) := by
  obtain ⟨eqs,edges,_⟩ :=
    future_source_packet_agrees_with_s2_equations_and_interval_membership exactPrefix source
  have lowering := (original_lowering_iff_independent_exact_prefix auth call).mpr exactPrefix
  have separated := accepted_original_lowering_has_disjoint_output_and_ordinary_coordinates lowering mem
  exact ⟨fun e h => separated.1 e (eqs ▸ h),
    fun e h => separated.2 e ((edges e).mp h)⟩

/-- Equality of the address list, not just of its membership set;
and no selected or written step may be prepended on the raw side. -/
theorem future_authored_wire_has_the_same_complete_raw_addresses_and_blank_steps
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {ordinaryInput : Prefix}
    {sel : Pick} {after : After} {wire : I116.FileWire}
    (auth : AuthoredFile b f) (call : CallAt f q c)
    (ex : ExactPrefix f q c ordinaryInput) (w : I116.ExactAuthoredWire f q c sel after wire) :
    ordinaryInput.equations[wire.core.receiverEq]? = some (SurfaceA1Goal570.RootRow q) ∧
      ordinaryInput.eqAddresses = wire.rawAddresses ∧
      ordinaryInput.preSteps = wire.rawSteps := by
  have ingress := original_lowering_has_the_complete_ordered_raw_wire_and_empty_steps
    ((original_lowering_iff_independent_exact_prefix auth call).mpr ex)
  refine ⟨w.1.symm ▸ ingress.1,?_,ingress.2.2.2.trans w.2.2.1.symm⟩
  rw [ingress.2.1,ex.2.2.1,w.2.1]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S2
