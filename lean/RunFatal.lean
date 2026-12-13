import Fresh.CaseMessage
import Lean.Data.Json

/-! Compare the two uses of a nonrecoverable failure. A forwarded
    operation is never accepted as an abnormal termination. -/
open Fresh.Effect Fatal
open Lean (Json toJson)

def observe : Run 1 Nat → Json
  | .ret (.ok x) => toJson x
  | .ret (.error _) => .null
  | .ask .. => .str "unexpected request"

def diagnostic (xs : List Nat) (i : Int) : Json :=
  match Branch.CaseTable.Message.index (k := 1) xs i with
  | some (.ret (.ok _)) => .null
  | some (.ret (.error msg)) => toJson msg
  | _ => .str "invalid terminal outcome"

def source (xs : List Nat) :=
  let calls := String.join (xs.map fun x => "f " ++ toString x ++ "; ")
  let body := if xs.isEmpty then "()" else "{ " ++ calls ++ "() }"
  "my r = ref { run: \\f -> " ++ body ++ " }\nr.get()"

def main : IO Unit := do
  let lists : List (List Nat) := [[],[7],[42,7],[0,8,9]]
  for xs in lists do
    for i in [(-1 : Int),0,1,2,3,2^100,-(2^100 : Int)] do
      IO.println (Json.mkObj [
        ("source",toJson (source xs)),("xs",toJson xs),("i",toJson (toString i)),
        ("first",observe (read (raw ⟨0,0⟩) "missing" (invoke xs))),
        ("message",diagnostic xs i),("item",observe (index "bounds" xs i))]).compress
