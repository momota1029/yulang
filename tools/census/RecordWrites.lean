import Yulang.RecordObservation

/-! Executable side of record_writes.py. Infer and run the selected
read after a write. Reject an undecided constraint or an unexpected
request. Field identifiers are independent of declaration order. -/
open Yulang Yulang.OperationalTyping Yulang.Directed Yulang.UnifiedInference
open Yulang.UnifiedInference.FieldInference

private def initial : List Nat → Σ l : Layout, Expr 1 Nat Nat [] l.shape
  | [] => ⟨.atom, .lit 0⟩
  | [k] => ⟨.atom, .lit k⟩
  | k :: j :: ks =>
    let ⟨l, e⟩ := initial (j :: ks)
    ⟨.pair .atom l, .pair (.lit k) e⟩

private def readAfter {names : List Nat} {l : Layout} {key : Nat}
    (e : Expr 1 Nat Nat [] l.shape) (p : Slot names l key .atom) (k : Nat) :
    Option Nat := do
  let ⟨.atom, q⟩ ← slot k names l | none
  let expr := q.emit (p.update e (.lit 99))
  let scheme := UnifiedInference.infer (α := Empty) [] (.last expr)
  guard (checkInstance scheme Empty.elim (.base .unit, []) == some true)
  let .pure value := SignedHandler.run Env.nil expr | none
  return value

private def check (count reverse key readKey : Nat) : Option String := do
  let labels := List.range count
  let names := if reverse = 0 then labels else labels.reverse
  let δ : Decls 1 Nat Nat := ⟨fun _ => some names, fun _ => none⟩
  let ⟨l, e⟩ := initial names
  let ⟨.atom, p⟩ ← RecordObservation.select δ (fun _ => true) 0 key names l | none
  let selected ← readAfter e p readKey
  let parts ← names.mapM fun k => do
    let v ← readAfter e p k
    return ("f" ++ toString k, toString v)
  return toString selected ++ " " ++ RecordObservation.display parts

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match (line.trimAscii.toString.splitOn " ").mapM String.toNat? with
    | some [count, reverse, key, readKey] =>
        IO.println ((check count reverse key readKey).getD "undecided")
    | _ => throw (IO.userError "expected width, order, written and read slots")
