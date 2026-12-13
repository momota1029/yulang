import Fresh.UnionPacked
import Lean.Data.Json

/-! Compare the two branch syntaxes with the same resolved term. Include
    rejected declarations and calls as well as observations at several depths. -/
namespace Fresh.Interval.UnionFlow.Export
open Lean (Json toJson)

def outcome : Outcome → Json
  | .ok (.num n) => Json.mkObj [("Num",toJson (toString n))]
  | .ok (.bit b) => Json.mkObj [("Bit",toJson b)]
  | .ok (.text t) => Json.mkObj [("Text",toJson t)]
  | .abort msg => Json.mkObj [("Abort",toJson msg)]
  | .timeout => .str "Timeout"
  | .stuck => .str "Stuck"

def label : Base → String
  | .int => "int"
  | .str => "str"
  | .bool => "bool"

def shape (t : Base → Bool) : String :=
  match (atoms.filter t).map label with
  | [] => "never"
  | parts => String.intercalate " | " parts

def entry (r : Specialize.Record) :=
  let output := match r.returns.map label with
    | [] => "never"
    | types => String.intercalate " | " types
  Json.arr #[toJson r.pc,toJson output,toJson r.calls]

def sample (src : String) (d : Defs) (names : List Nat) : IO Unit := do
  let report := (Module.mk names d).build 0 .bool
  let code := report.program
  let other := ((Module.mk names.reverse d).build 0 .bool).program
  if code.map (shape ·.returns) != other.map (shape ·.returns) then throw (IO.userError src)
  let mut samples := #[]
  let mut entries := #[]
  let built := Specialize.produce ⟨names,d⟩
  if built.pops != report.pops then throw (IO.userError src)
  if let some p := code then
    let some file := built.packed | throw (IO.userError src)
    let some image := Specialize.unpack file | throw (IO.userError src)
    let table := Specialize.load image
    entries := (file.entries.map entry).toArray
    let some main := table.read (Specialize.key 0 .bool) | throw (IO.userError src)
    if main.returns != atoms.filter p.returns then throw (IO.userError src)
    for n in [0,1,2,3,4,7,12] do
      let v := run d n 0 (.bit false)
      if v != drive p.code n 0 (.bit false) then throw (IO.userError src)
      if v != Specialize.drive table n (Specialize.key 0 .bool) (.bit false) then
        throw (IO.userError src)
      samples := samples.push (toJson (n,outcome v))
  else if built.packed.isSome then throw (IO.userError src)
  IO.println (Json.mkObj [("entries",.arr entries),("source",toJson src),("ty",toJson (code.map fun p => shape p.returns)),
    ("samples",.arr samples)]).compress

def choices (i : Nat) : List (String × Expr) :=
  [("\"ok\"",.lit i (.text "ok")), ("1",.lit i (.num 1)),
   ("id false",.call i 1 (.lit (i+1) (.bit false))),
   ("builtin::abort \"bad\"",.abort i (.lit (i+1) (.text "bad"))),
   ("builtin::abort 1",.abort i (.lit (i+1) (.num 1))),
   ("\"%{b}\"",.display i (.read 5))]

def parity (i f : Nat) (done : Expr) : Def :=
  ⟨i,.branch (i+1) (.binary (i+2) .eq (.read i) (.lit (i+3) (.num 0))) done
      (.call (i+4) f (.binary (i+5) .sub (.read i) (.lit (i+6) (.num 1))))⟩

def cases : IO Unit := do
  for (l,left) in choices 7 do
    for (r,right) in choices 9 do
      for (t,test) in [("true",Value.bit true),("false",.bit false),("0",.num 0)] do
        let d : Defs := fun
          | 0 => ⟨0,.call 1 1 (.call 2 2 (.lit 3 test))⟩
          | 1 => ⟨4,.read 4⟩
          | _ => ⟨5,.branch 6 (.read 5) left right⟩
        for body in ["if b: " ++ l ++ " else: " ++ r,
            "case b: false -> " ++ r ++ ", true -> " ++ l] do
          sample ("my id x = x\nmy pick b = " ++ body ++ "\nid (pick " ++ t ++ ")") d [0,1,2]
  for n in [0,1,4,5,12] do
    let d : Defs := fun
      | 0 => ⟨0,.call 1 1 (.lit 2 (.num n))⟩
      | 1 => parity 3 2 (.lit 10 (.text "even"))
      | _ => parity 11 1 (.abort 18 (.lit 19 (.text "odd")))
    sample ("my even n = if n == 0: \"even\" else: odd (n - 1)\n" ++
      "my odd n = if n == 0: builtin::abort \"odd\" else: even (n - 1)\neven " ++ toString n)
      d [0,1,2]
  for flag in [true,false] do
    let d : Defs := fun
      | 0 => ⟨0,.bind 1 (.call 2 2 (.lit 3 (.bit flag))) (.call 4 2 (.read 1))⟩
      | 1 => ⟨5,.read 5⟩
      | _ => ⟨6,.call 7 1 (.read 6)⟩
    sample ("my id x = x\nmy copy x = id x\nmy n = copy " ++ toString flag ++ "\ncopy n")
      d [0,1,2]

  for flag in [true,false] do
    let d : Defs := fun
      | 0 => ⟨0,.call 1 1 (.branch 2 (.lit 3 (.bit flag))
          (.call 4 1 (.binary 5 .add (.lit 6 (.num 9)) (.abort 7 (.lit 8 (.text "bad")))))
          (.call 9 1 (.lit 10 (.text "kept"))))⟩
      | _ => ⟨11,.read 11⟩
    sample ("my id x = x\nid (if " ++ toString flag ++
      ": id (9 + (builtin::abort \"bad\")) else: id \"kept\")") d [0,1]
  sample "my id x = x\nid (builtin::abort \"bad\")" (fun
    | 0 => ⟨0,.call 1 1 (.abort 2 (.lit 3 (.text "bad")))⟩
    | _ => ⟨4,.read 4⟩) [0,1]

end Fresh.Interval.UnionFlow.Export

def main := Fresh.Interval.UnionFlow.Export.cases
