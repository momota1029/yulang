import Yulang.GeneralDeclarativeI65I74SurfaceA2S5PayloadReturn605

/-! Supply the exact structural step and both actual endpoint values
from one original file. This is the input to, not the conclusion of,
the planned variance-aware quotient and K2 proof. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Payload
open SurfaceA2Goal594 S1 S1.File596 S4 S5
open SurfaceA1Goal570 (itemType returned)

structure PhysicalEndpointReceipt (b : ByteArray) (f : File) (q : Nat) (c : Call)
    (step : Step) : Prop where
  jointly : ∃ (p : S4.Prepared) (seats : List Seat) (d : Demand) (attempts : List Attempt),
    rosterOriginal b q = some (p,seats) ∧
    prepareOriginal b q = some p ∧
    ExactOriginalRoster b f q c p seats ∧
    let t := Trace.inspected d
      (.recordRoot step.recOwner step.label step.sourceEntry step.sourcePort) attempts
    runOriginal b q = some t ∧ ExactFirstInspection b f q c p seats t ∧
    ExactContinuation f q c t (some step) ∧
    step.sourcePort ≠ step.targetPort ∧
    (p.leastModel step.sourcePort).1 = (p.leastModel step.targetPort).1

private theorem roster_success_carries_its_actual_preparation
    {b : ByteArray} {q : Nat} {p : S4.Prepared} {seats : List Seat}
    (roster : rosterOriginal b q = some (p,seats)) :
    prepareOriginal b q = some p := by
  unfold rosterOriginal at roster
  cases prep : prepareOriginal b q with
  | none => simp [prep] at roster
  | some x =>
    cases written : atStmt x.origins.file q with
    | none => simp [prep,written] at roster
    | some stmt =>
      cases stmt <;> simp [prep,written] at roster
      exact congrArg some roster.1

/-- From original bytes, an actual payload continuation carries the
same source-anchored first read, two different physical ports, and a
literal equality of their values in the original solver assignment. -/
theorem authored_original_continuation_supplies_its_verified_endpoint_receipt
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {step : Step}
    (auth : AuthoredFile b f) (call : CallAt f q c)
    (followed : followOriginal b q = some (some step)) :
    PhysicalEndpointReceipt b f q c step := by
  obtain ⟨p,seats,t,result,roster,exactRoster,ran,first,read,meaning⟩ :=
    unchanged_scoped_s5c_original_payload_continuation_holds b f q c auth call
  have same := Option.some.inj (read.symm.trans followed)
  subst result
  have prep := roster_success_carries_its_actual_preparation roster
  cases t with
  | noUniqueRoot | noWrittenWhere | noChildHead =>
    simp [ExactContinuation] at meaning
  | inspected d o attempts =>
    cases o with
    | named _ _ _ => simp [ExactContinuation] at meaning
    | recordRoot i l entry port =>
      have parts := meaning
      obtain ⟨_,_,_,_,_,_,_,_,_,sameStep,_⟩ := parts
      subst step
      have obs := (show ExactOuter f q c p (.recordRoot i l entry port) by
        obtain ⟨_,_,_,out,_,_,_⟩ := first
        exact out)
      obtain ⟨distinct,equal⟩ :=
        actual_recursive_inspection_ports_are_distinct_but_carry_equal_solved_types
          prep exactRoster.prepared obs
      exact ⟨p,seats,d,attempts,roster,prep,exactRoster,ran,first,meaning,distinct,equal⟩


/-- The reachable recursive first-read branch supplies the endpoint
receipt without asking the caller for a structural step or a solve. -/
theorem authored_recursive_first_read_supplies_the_followed_endpoint
    {b : ByteArray} {f : File} {q : Nat} {c : Call}
    {d : Demand} {i l entry port : Nat} {attempts : List Attempt}
    (auth : AuthoredFile b f) (call : CallAt f q c)
    (observed : runOriginal b q = some (.inspected d (.recordRoot i l entry port) attempts)) :
    ∃ step, followOriginal b q = some (some step) ∧
      PhysicalEndpointReceipt b f q c step := by
  obtain ⟨_,_,t,next,_,_,first,_,ran,meaning⟩ :=
    unchanged_scoped_s5c_original_payload_continuation_holds b f q c auth call
  have same := Option.some.inj (first.symm.trans observed)
  subst t
  cases next with
  | none => exact False.elim meaning
  | some step => exact ⟨step,ran,authored_original_continuation_supplies_its_verified_endpoint_receipt
      auth call ran⟩


theorem verified_endpoint_source_port_belongs_to_the_original_call
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {s : Step}
    (receipt : PhysicalEndpointReceipt b f q c s) :
    s.sourcePort = itemType q := by
  obtain ⟨_,_,_,_,_,_,_,_,_,exactPhysical,_,_⟩ := receipt.jointly
  obtain ⟨_,_,_,_,_,_,_,_,realPort,_,_⟩ := exactPhysical
  exact realPort

/-- Same recursion and same lexical where do not make the two
original call ports interchangeable. -/
theorem a_payload_receipt_cannot_be_replayed_at_a_distinct_original_call
    {b : ByteArray} {f : File} {q q' : Nat} {c c' : Call} {s : Step}
    (auth : AuthoredFile b f) (call : CallAt f q c) (other : CallAt f q' c')
    (different : q ≠ q') (ran : followOriginal b q = some (some s)) :
    followOriginal b q' ≠ some (some s) := by
  intro copied
  have a := verified_endpoint_source_port_belongs_to_the_original_call
    (authored_original_continuation_supplies_its_verified_endpoint_receipt auth call ran)
  have z := verified_endpoint_source_port_belongs_to_the_original_call
    (authored_original_continuation_supplies_its_verified_endpoint_receipt auth other copied)
  apply different
  have ports := a.symm.trans z
  simp only [itemType] at ports
  omega

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Payload
