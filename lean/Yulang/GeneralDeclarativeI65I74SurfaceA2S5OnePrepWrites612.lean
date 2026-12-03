import Yulang.GeneralDeclarativeI65I74SurfaceA2S5K2Cover612
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5RoutedTrace611

/-! Same stage operations as C611, now with no need to reopen the file
inside the shared K2 guard. Prepared is internal; equality to actual
writes is conditional on it being the computed original context. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.OnePrep612
open SurfaceA2Goal594 S1 S1.File596 S4 S5 Childless PostOutput Packet609 Canonical610
open PreHead PreHead.Ground Routed611

def soleChildOnePrep (q : Nat) (p : Prepared) : Option ChildReceipt := do
  let .ordinaryProbe (.inspected d h@(.named _ _ _) attempts) ← onePreparedGuard p q | none
  let [a] := attempts.filter Attempt.affirmed | none
  let row ← p.declarations[a.implOrdinal]?
  if row.source == a.implOwner then some ⟨d,h,a,row⟩ else none

def directRootOnePrep (q : Nat) (p : Prepared) : Option DirectRootRead := do
  let .ordinaryProbe (.noWrittenWhere seat) ← onePreparedGuard p q | none
  let row ← p.declarations[seat.ordinal]?
  return ⟨seat,row⟩

def directWriteOnePrep (q : Nat) (p : Prepared) : Option DirectResult := do
  let original ← directRootOnePrep q p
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

def literalInputsOnePrep (q : Nat) (p : Prepared) : Option LiteralInputs := do
  let child ← soleChildOnePrep q p
  let parent ← p.declarations[child.demand.parent.ordinal]?
  let [clause] := parent.declaration.requirements | none
  let [expected] := clause.outputs | none
  let [produced] := child.row.declaration.associated | none
  let .app ctor [] := produced.rhs | none
  let writer ← S2.readReservation p.scheme.originalPrefix child.row.source .implResult
  let site ← S2.readReservation p.scheme.originalPrefix child.demand.parent.implOwner .whereResult
  return ⟨child,produced,expected,writer,site,ctor⟩

def childWriteOnePrep (q : Nat) (p : Prepared) : Option PostedLiteral := do
  let x ← literalInputsOnePrep q p
  let address := (raw p.scheme).equations.length
  let graph := appendLiteral p.scheme x.writer.id x.ctor
  let eqn ← graph.equations[address]?
  let post := overwriteLiteral p.leastModel eqn.left x.ctor
  let observed ← readNullary (post eqn.left).1
  return ⟨x,q,x.writer.source,x.writer.implOrdinal,x.writer.mark.span.startByte,address,eqn.left,observed⟩

def settlementOnePrep (q : Nat) (p : Prepared) : Option (PostedLiteral × WhereValue) := do
  let x ← childWriteOnePrep q p
  let r ← comparePosted x
  let v ← settleReadback r
  return (x,v)

def parentRhsOnePrep (q : Nat) (p : Prepared) : Option ParentRhs := do
  let (x,v) ← settlementOnePrep q p
  let row ← p.declarations[x.input.child.demand.parent.ordinal]?
  let [rhs] := row.declaration.associated | none
  let ctor ← resolveParentRhs v rhs.rhs
  let r ← S2.readReservation p.scheme.originalPrefix x.input.child.demand.parent.implOwner .implResult
  return ⟨x,v,rhs,r,ctor⟩

def bothWritesOnePrep (q : Nat) (p : Prepared) : Option PostedParent := do
  let plan ← parentRhsOnePrep q p
  let old := plan.child
  let after := appendParentLiteral p.scheme old.outputSlot old.input.ctor plan.source.id plan.ctor
  let addr := old.rawAddress + 1
  let childEq ← after.equations[old.rawAddress]?
  let parentEq ← after.equations[addr]?
  let m := postBoth p.leastModel childEq.left old.input.ctor parentEq.left plan.ctor
  let child ← readNullary (m childEq.left).1
  let parent ← readNullary (m parentEq.left).1
  return ⟨plan,addr,parentEq.left,child,parent⟩

theorem same_soleChildOnePrep
    {b : ByteArray} {q : Nat} {p : Prepared} {ss : List Seat}
    (ready : rosterOriginal b q = some (p,ss)) :
    soleChildOnePrep q p = soleChildUsing b q p := by
  simp only [soleChildOnePrep,soleChildUsing,shared_guard_preserves_the_k2_stop_and_every_ordinary_trace ready, preparing_once_preserves_k2_stop_payload_and_fallback_trace ready] <;> rfl

theorem same_directRootOnePrep
    {b : ByteArray} {q : Nat} {p : Prepared} {ss : List Seat}
    (ready : rosterOriginal b q = some (p,ss)) :
    directRootOnePrep q p = directRootUsing b q p := by
  simp only [directRootOnePrep,directRootUsing,shared_guard_preserves_the_k2_stop_and_every_ordinary_trace ready, preparing_once_preserves_k2_stop_payload_and_fallback_trace ready] <;> rfl

theorem same_directWriteOnePrep
    {b : ByteArray} {q : Nat} {p : Prepared} {ss : List Seat}
    (ready : rosterOriginal b q = some (p,ss)) :
    directWriteOnePrep q p = directWriteUsing b q p := by
  simp only [directWriteOnePrep,directWriteUsing,same_directRootOnePrep ready] <;> rfl

theorem same_literalInputsOnePrep
    {b : ByteArray} {q : Nat} {p : Prepared} {ss : List Seat}
    (ready : rosterOriginal b q = some (p,ss)) :
    literalInputsOnePrep q p = literalInputsUsing b q p := by
  simp only [literalInputsOnePrep,literalInputsUsing,same_soleChildOnePrep ready] <;> rfl

theorem same_childWriteOnePrep
    {b : ByteArray} {q : Nat} {p : Prepared} {ss : List Seat}
    (ready : rosterOriginal b q = some (p,ss)) :
    childWriteOnePrep q p = childWriteUsing b q p := by
  simp only [childWriteOnePrep,childWriteUsing,same_literalInputsOnePrep ready] <;> rfl

theorem same_settlementOnePrep
    {b : ByteArray} {q : Nat} {p : Prepared} {ss : List Seat}
    (ready : rosterOriginal b q = some (p,ss)) :
    settlementOnePrep q p = settlementUsing b q p := by
  simp only [settlementOnePrep,settlementUsing,same_childWriteOnePrep ready] <;> rfl

theorem same_parentRhsOnePrep
    {b : ByteArray} {q : Nat} {p : Prepared} {ss : List Seat}
    (ready : rosterOriginal b q = some (p,ss)) :
    parentRhsOnePrep q p = parentRhsUsing b q p := by
  simp only [parentRhsOnePrep,parentRhsUsing,same_settlementOnePrep ready] <;> rfl

theorem same_bothWritesOnePrep
    {b : ByteArray} {q : Nat} {p : Prepared} {ss : List Seat}
    (ready : rosterOriginal b q = some (p,ss)) :
    bothWritesOnePrep q p = bothWritesUsing b q p := by
  simp only [bothWritesOnePrep,bothWritesUsing,same_parentRhsOnePrep ready] <;> rfl


end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.OnePrep612
