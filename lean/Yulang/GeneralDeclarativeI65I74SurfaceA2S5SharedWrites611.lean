import Yulang.GeneralDeclarativeI65I74SurfaceA2S5SharedProbe611

/-! Share original solver rows/model/metadata through the ordinary
probe, guarded sole-child read, and original write stages. These parameterized
internals are exact only at a genuine reused roster, not bare inputs. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Routed611
open SurfaceA2Goal594 S1 S1.File596 S4 S5 Childless PostOutput Packet609 Canonical610
open PreHead PreHead.Ground

def directRootUsing (b : ByteArray) (q : Nat) (p : Prepared) : Option DirectRootRead := do
  let .ordinaryProbe (.noWrittenWhere seat) ← guardedProbeUsing b q p | none
  let row ← p.declarations[seat.ordinal]?
  return ⟨seat,row⟩

def directWriteUsing (b : ByteArray) (q : Nat) (p : Prepared) : Option DirectResult := do
  let original ← directRootUsing b q p
  match original.row.declaration.associated with
  | [] => return ⟨original,q,.noOutput⟩
  | [eqn] =>
    let .app ctor [] := eqn.rhs | none
    let writer ← S2.readReservation p.scheme.originalPrefix original.seat.implOwner .implResult
    let address := (raw p.scheme).equations.length
    let graph := appendLiteral p.scheme writer.id ctor
    let row ← graph.equations[address]?
    let newValue ← readNullary (overwriteLiteral p.leastModel row.left ctor row.left).1
    return ⟨original,q,.literal eqn writer address newValue⟩
  | _ => none

theorem shared_direct_root_is_the_actual_direct_root
    {b : ByteArray} {q : Nat} {p : Prepared} {ss : List Seat}
    (ready : rosterOriginal b q = some (p,ss)) :
    directRootUsing b q p = readDirectRoot b q := by
  rw [directRootUsing,shared_guard_preserves_the_k2_stop_and_every_ordinary_trace ready]
  cases check : guardOriginalFirstProbe b q with
  | none => simp [readDirectRoot,check]
  | some got =>
    cases got with
    | stopsAtRecursiveRoot d o s => simp [readDirectRoot,check]
    | ordinaryProbe tr => cases tr <;> simp [readDirectRoot,check,ready]

theorem shared_direct_write_is_the_actual_direct_write
    {b : ByteArray} {q : Nat} {p : Prepared} {ss : List Seat}
    (ready : rosterOriginal b q = some (p,ss)) :
    directWriteUsing b q p = readDirectResult b q := by
  rw [directWriteUsing,shared_direct_root_is_the_actual_direct_root ready]
  cases read : readDirectRoot b q <;> simp [readDirectResult,read,ready] <;> rfl

def literalInputsUsing (b : ByteArray) (q : Nat) (p : Prepared) : Option LiteralInputs := do
  let child ← soleChildUsing b q p
  let parent ← p.declarations[child.demand.parent.ordinal]?
  let [clause] := parent.declaration.requirements | none
  let [expected] := clause.outputs | none
  let [produced] := child.row.declaration.associated | none
  let .app ctor [] := produced.rhs | none
  let writer ← S2.readReservation p.scheme.originalPrefix child.row.source .implResult
  let site ← S2.readReservation p.scheme.originalPrefix child.demand.parent.implOwner .whereResult
  return ⟨child,produced,expected,writer,site,ctor⟩

def childWriteUsing (b : ByteArray) (q : Nat) (p : Prepared) : Option PostedLiteral := do
  let x ← literalInputsUsing b q p
  let address := (raw p.scheme).equations.length
  let graph := appendLiteral p.scheme x.writer.id x.ctor
  let eqn ← graph.equations[address]?
  let post := overwriteLiteral p.leastModel eqn.left x.ctor
  let observed ← readNullary (post eqn.left).1
  return ⟨x,q,x.writer.source,x.writer.implOrdinal,x.writer.mark.span.startByte,address,eqn.left,observed⟩

def settlementUsing (b : ByteArray) (q : Nat) (p : Prepared) : Option (PostedLiteral × WhereValue) := do
  let x ← childWriteUsing b q p
  let r ← comparePosted x
  let v ← settleReadback r
  return (x,v)

def parentRhsUsing (b : ByteArray) (q : Nat) (p : Prepared) : Option ParentRhs := do
  let (x,v) ← settlementUsing b q p
  let row ← p.declarations[x.input.child.demand.parent.ordinal]?
  let [rhs] := row.declaration.associated | none
  let ctor ← resolveParentRhs v rhs.rhs
  let r ← S2.readReservation p.scheme.originalPrefix x.input.child.demand.parent.implOwner .implResult
  return ⟨x,v,rhs,r,ctor⟩

def bothWritesUsing (b : ByteArray) (q : Nat) (p : Prepared) : Option PostedParent := do
  let plan ← parentRhsUsing b q p
  let old := plan.child
  let after := appendParentLiteral p.scheme old.outputSlot old.input.ctor plan.source.id plan.ctor
  let addr := old.rawAddress + 1
  let childEq ← after.equations[old.rawAddress]?
  let parentEq ← after.equations[addr]?
  let m := postBoth p.leastModel childEq.left old.input.ctor parentEq.left plan.ctor
  let child ← readNullary (m childEq.left).1
  let parent ← readNullary (m parentEq.left).1
  return ⟨plan,addr,parentEq.left,child,parent⟩

theorem shared_literal_inputs_are_the_actual_sole_child_inputs
    {b : ByteArray} {q : Nat} {p : Prepared} {ss : List Seat}
    (ready : rosterOriginal b q = some (p,ss)) :
    literalInputsUsing b q p = readInputs b q := by
  rw [literalInputsUsing,shared_sole_child_lookup_preserves_the_exact_original_typed_row ready]
  cases read : readSoleOrdinaryChild b q <;> simp [readInputs,read,ready] <;> rfl

theorem shared_child_write_is_the_actual_child_write
    {b : ByteArray} {q : Nat} {p : Prepared} {ss : List Seat}
    (ready : rosterOriginal b q = some (p,ss)) :
    childWriteUsing b q p = writeAndRead b q := by
  rw [childWriteUsing,shared_literal_inputs_are_the_actual_sole_child_inputs ready]
  cases read : readInputs b q <;> simp [writeAndRead,read,ready]

theorem shared_settlement_keeps_late_output_mismatch_and_capture
    {b : ByteArray} {q : Nat} {p : Prepared} {ss : List Seat}
    (ready : rosterOriginal b q = some (p,ss)) :
    settlementUsing b q p = readSettlement b q := by
  rw [settlementUsing,shared_child_write_is_the_actual_child_write ready]
  cases write : writeAndRead b q with
  | none => simp [readSettlement,readAfterWrite,write]
  | some x =>
    cases r : comparePosted x <;> simp [readSettlement,readAfterWrite,write,r]

theorem shared_parent_rhs_is_the_actual_settled_parent_rhs
    {b : ByteArray} {q : Nat} {p : Prepared} {ss : List Seat}
    (ready : rosterOriginal b q = some (p,ss)) :
    parentRhsUsing b q p = readParentRhs b q := by
  rw [parentRhsUsing,shared_settlement_keeps_late_output_mismatch_and_capture ready]
  cases read : readSettlement b q with
  | none => simp [readParentRhs,read]
  | some a => cases a; simp [readParentRhs,read,ready] <;> rfl

theorem shared_parent_write_is_the_actual_two_row_post_write_read
    {b : ByteArray} {q : Nat} {p : Prepared} {ss : List Seat}
    (ready : rosterOriginal b q = some (p,ss)) :
    bothWritesUsing b q p = readParentAfterWrite b q := by
  rw [bothWritesUsing,shared_parent_rhs_is_the_actual_settled_parent_rhs ready]
  cases read : readParentRhs b q <;> simp [readParentAfterWrite,read,ready]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Routed611
