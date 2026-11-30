import Yulang.GeneralDeclarativeI65I74StructuralWhereAssociatedEntry432

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalHandoff530
open Check408 (Write encodeRhs)
open WhereAssociated432 (compareWrites432 compare_writes_exact432)

structure HandoffAddress530 where
  caller : List Nat
  binderName : Nat
  binderClauseId : Nat
  sourceClauseOrdinal : Nat
  sourceOutputOrdinal : Nat
  destinationClauseOrdinal : Option Nat
  destinationOutputOrdinal : Nat
  deriving DecidableEq, Repr

/-- Both writes are the original B6 encodings. The lexical route has
its own physical addresses and cannot be inferred from target equality. -/
structure HandoffWire530 where
  address : HandoffAddress530
  source : Write
  receiver : Write

def checkHandoffWire530 (actual offered : HandoffWire530) : Bool :=
  decide (offered.address = actual.address) &&
    compareWrites432 [offered.source,offered.receiver] [actual.source,actual.receiver]

theorem checked_handoff_wire_has_the_exact_route_and_the_both_original_typed_rows530
    (actual offered : HandoffWire530) :
    checkHandoffWire530 actual offered = true ↔ offered = actual := by
  unfold checkHandoffWire530
  rw [Bool.and_eq_true,decide_eq_true_eq,compare_writes_exact432]
  cases actual
  cases offered
  simp

def checkHandoffTape530 : List HandoffWire530 → List HandoffWire530 → Bool
  | [],[] => true
  | a::as,b::bs => checkHandoffWire530 a b && checkHandoffTape530 as bs
  | _,_ => false

theorem check_handoff_tape_reflects_exact_order_length_and_both_typed_rows530
    (actual offered : List HandoffWire530) :
    checkHandoffTape530 actual offered = true ↔ offered = actual := by
  induction actual generalizing offered with
  | nil => cases offered <;> simp [checkHandoffTape530]
  | cons a rest ih =>
    cases offered with
    | nil => simp [checkHandoffTape530]
    | cons b tail =>
      simp only [checkHandoffTape530,Bool.and_eq_true,
        checked_handoff_wire_has_the_exact_route_and_the_both_original_typed_rows530,ih,
        List.cons.injEq]

def eventWrite530 {s : State} {q : Request} (e : Event s q)
    (i : Fin q.demand.outputs.length) : Write :=
  ⟨q.occurrence,e.frame.ordinal,i.val,q.demand.outputs[i],
    (e.outputs i).body,encodeRhs (e.outputs i).rhs⟩

end Yulang.GeneralDeclarativeI65.I72.OriginalHandoff530
