import Fresh.EscapeBound
import Fresh.HandlerExport

/-! Export closed calls and nominal payloads. Compare the source and
    machine at two replies per suspension before exporting the trace. -/
namespace Fresh.Effect.Branch.Escape.Export
open Lean (Json toJson)
open Machine.Export

def pointJson : Point → Json
  | .int _ => Machine.Export.tag "Int" .null
  | .bit b => Machine.Export.tag "Bit" (toJson b)
  | .tag t x => Machine.Export.tag "Tag" (toJson (t,pointJson x))

def summary (s : Summary n) := Json.mkObj [
  ("values",toJson (s.vals.map pointJson)),("row",toJson (s.row.map mark))]

def permit : Permission → Json
  | .hidden => .str "Hidden"
  | .glob => .str "Glob"
  | .only ps => Machine.Export.tag "Only" (toJson ps)

def source (f : Source n) := Json.mkObj [
  ("action",instr (Machine.emit f.action)),("permit",permit f.permit),
  ("rules",toJson (f.rules.map fun r => Json.mkObj [
    ("target",mark r.target),("literal",toJson r.literal),("body",instr (Machine.emit r.body))])),
  ("normal",instr (Machine.emit f.normal))]

inductive Probe (n : Nat) (α : Type) where
  | done (v : Value)
  | ask (o : Mark n) (x : Nat) (next : Nat → α)

def sample {α : Type} (run : α → Option (Probe n α)) : Nat → Run n → α → IO Json
  | 0, _, _ => throw (IO.userError "unexpected request depth")
  | depth+1,t,q => do
    match t, run q with
    | .ret (some v), some (.done w) =>
      unless v = w do throw (IO.userError "wrong value")
      return Machine.Export.tag "Return" (value v)
    | .ask o x k, some (.ask p y next) =>
      unless o = p ∧ x = y do throw (IO.userError "wrong request")
      let mut children := #[]
      for i in [0,7] do
        let child ← sample run depth (k i) (next i)
        children := children.push (toJson (i,child))
      return Machine.Export.tag "Request" (.arr #[mark o,toJson (x != 0),.arr children])
    | _, _ => throw (IO.userError "evaluation failed")

end Fresh.Effect.Branch.Escape.Export
