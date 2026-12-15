import Yulang.SccProjection
import Lean.Data.Json

open Lean Yulang.UnifiedInference.SccProjection

private def decode (line : String) : Except String Trace := do
  let .arr #[g, flags, roots, h] ← Json.parse line | throw "expected four arrays"
  let before : Graph ← fromJson? g
  let seeds : Array Bool ← fromJson? flags
  if seeds.size != before.size then throw "seed vector length"
  let active := (List.range seeds.size).filter fun i => seeds[i]?.getD false
  return ⟨before, active, ← fromJson? roots, ← fromJson? h⟩

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match decode line with
    | .error message => throw (IO.userError message)
    | .ok t => IO.println (if t.accepts then "accept" else "reject")
