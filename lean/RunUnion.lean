import Fresh.UnionPacked
import Fresh.HandlerExport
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

open Fresh.Effect.Branch.Machine.Export (mark pat value) in
open Fresh.Effect.Branch.Machine.Export renaming tag → wireTag in
def token {n : Nat} : Action.Tape.Token n → Json
  | .lit v => wireTag "Lit" (value v)
  | .read i => wireTag "Read" (toJson i)
  | .seq => .str "Seq"
  | .tag s => wireTag "Tag" (toJson s)
  | .zero => .str "Zero"
  | .send m b => wireTag "Send" (toJson (mark m,b != 0))
  | .resume i r => wireTag "Resume" (toJson (i,r))
  | .resumeVar i j => wireTag "ResumeVar" (toJson (i,j))
  | .cases b => wireTag "Cases" (toJson b)
  | .install ops vals => wireTag "Install" (toJson (ops,vals))
  | .arm m p g more => wireTag "Arm" (.arr #[toJson (m.map mark),pat p,toJson g,toJson more])

-- The outer code uses different traversal orders in the two formats.
-- Rebuild the shared bodies, then compare handler arrays in program order.
def actions (i : Nat) : Code → List (Nat × Json) → List (Nat × Json)
  | .action (some p) k,t =>
    let h := Specialize.Flat.freeze p
    (i,Json.mkObj [("fuel",toJson h.fuel),("code",toJson (h.items.map token))]) :: actions i k t
  | .save _ b k,t => actions i b (actions i k t)
  | .test a b k,t => actions i a (actions i b (actions i k t))
  | .ret,t | .stop,t => t
  | .push _ k,t | .action none k,t | .load _ k,t | .call _ k,t
  | .op _ k,t | .display k,t => actions i k t

def sample (src : String) (d : Defs) (names : List Nat)
    (fuel : Nat := 65536) (rejection : Option Json := none) : IO Unit := do
  let report := (Module.mk names d).build 0 .bool
  let code := report.program
  let other := ((Module.mk names.reverse d).build 0 .bool).program
  if code.map (shape ·.returns) != other.map (shape ·.returns) then throw (IO.userError src)
  let mut samples := #[]
  let mut entries := #[]
  let mut handlers := []
  let built := Specialize.produce ⟨names,d⟩
  if built.pops != report.pops then throw (IO.userError src)
  if let some p := code then
    if rejection.isSome then throw (IO.userError src)
    let some file := built.packed | throw (IO.userError src)
    let some image := Specialize.unpack file | throw (IO.userError src)
    let table := Specialize.load image
    entries := (file.entries.map entry).toArray
    let some bodies := Specialize.readBodies file.bodies | throw (IO.userError src)
    handlers := bodies.flatMap fun (i,c) => actions i c []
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
    ("samples",.arr samples),("handlers",toJson handlers),("fuel",toJson fuel),("rejection",toJson rejection)]).compress

def choices (i : Nat) : List (String × Expr) :=
  [("\"ok\"",.lit i (.text "ok")), ("1",.lit i (.num 1)),
   ("id false",.call i 1 (.lit (i+1) (.bit false))),
   ("builtin::abort \"bad\"",.abort i (.lit (i+1) (.text "bad"))),
   ("builtin::abort 1",.abort i (.lit (i+1) (.num 1))),
   ("\"%{b}\"",.display i (.read 5))]

def parity (i f : Nat) (done : Expr) : Def :=
  ⟨i,.branch (i+1) (.binary (i+2) .eq (.read i) (.lit (i+3) (.num 0))) done
      (.call (i+4) f (.binary (i+5) .sub (.read i) (.lit (i+6) (.num 1))))⟩

namespace Methods
open Fresh.Effect (Key raw)
open Fresh.Effect.Branch (Term)
open Fresh.Effect.Branch.Method (Body Source Scope)

def definitions : String :=
  "act ask:\n    our run(x: [ask] _) = catch x:\n" ++
  "        ask::choose true, k -> k(7)\n        v -> v\n" ++
  "    our finish(x: [_] _) = catch x:\n        choose b, _ -> 8\n" ++
  "    our choose: bool -> int\n    our flag(x: [ask] _) = catch x:\n" ++
  "        choose b, _ -> b\n" ++
  "act other:\n    our choose: bool -> int\n" ++
  "    our finish(x: [other] _) = catch x:\n        choose b, _ -> 9\n"

def choose : Key := ⟨0,0⟩
def first : Body 0 :=
  ⟨.only [0],.cons choose (some true) (.resume 0 7) none .nil,
    .cons .bind (.var 0) none .nil⟩
def finish : Body 0 := ⟨.glob,.cons choose none (.lit (.int 8)) none .nil,.nil⟩
def flag : Body 0 := ⟨.only [0],.cons choose none (.var 0) none .nil,.nil⟩
def outer : Body 0 := ⟨.only [1],.cons ⟨1,0⟩ none (.lit (.int 9)) none .nil,.nil⟩

def scope (name : Nat) : Scope 0 :=
  ⟨name,fun _ _ => [],⟨[],fun _ _ => none⟩,
    fun p m => match p,m with
      | 0,0 => some 0
      | 0,1 => some 1
      | 0,2 => some 2
      | 1,1 => some 3
      | _,_ => none,
    fun d => [first,finish,flag,outer][d]?⟩

def request (b : Bool) : Term 0 := .send (raw choose) b

def chain (x : Term 0) :=
  ((Source.action x).apply (.dot (scope 0))).apply (.dot (scope 1))

def recursive (s : String) (x : Source 0) (steps : Nat) : IO Unit :=
  sample (definitions ++ "my f n = if n == 0: (" ++ s ++ ") else: f (n - 1)\nf 2")
    (fun | 0 => ⟨0,.call 1 1 (.lit 2 (.num 2))⟩
         | _ => parity 3 1 (.action 10 (Action.prepare steps x))) [0,1] steps

def rejected (s : String) (x : Source 0) (cause : Json) : IO Unit :=
  sample (definitions ++ s) (fun _ => ⟨0,.action 1 (Action.prepare 80 x)⟩) [0] 80 (some cause)

def compare : IO Unit := do
  let pair := Expr.binary 1 .add (.action 2 (Action.prepare 80 (chain (request true))))
    (.action 3 (Action.prepare 80 ((Source.action (.send (raw ⟨1,0⟩) false)).apply (.dot (scope 1)))))
  sample (definitions ++ "((ask::choose true).run.finish) + ((other::choose false).finish)")
    (fun _ => ⟨0,pair⟩) [0] 80
  let sends := List.replicate 80 "ask::choose true"
  let block := (List.replicate 79 (request true)).foldl Term.bind (request true)
  recursive ("{" ++ String.intercalate "; " sends ++ "}.run.finish") (chain block) 2048
  for b in [true,false] do
    let send := "ask::choose " ++ toString b
    let a := Source.action (request b)
    let bit := a.apply (.dot (scope 2))
    for steps in [1,8,80] do
      recursive ("(" ++ send ++ ").run.finish") (chain (request b)) steps
      recursive ("ask::finish(ask::run (" ++ send ++ "))")
        ((a.apply (.explicit first)).apply (.explicit finish)) steps
      recursive ("{" ++ send ++ "; ask::choose true}.run.finish")
        (chain (.bind (request b) (request true))) steps
    sample (definitions ++ "my id y = y\nid ((" ++ send ++ ").flag)") (fun
      | 0 => ⟨0,.call 1 1 (.action 2 (Action.prepare 80 bit))⟩
      | _ => ⟨3,.read 3⟩) [0,1] 80
    sample (definitions ++ "((" ++ send ++ ").flag) + 1")
      (fun _ => ⟨0,.binary 1 .add (.action 2 (Action.prepare 80 bit)) (.lit 3 (.num 1))⟩) [0] 80
    rejected ("(" ++ send ++ ").run") (a.apply (.dot (scope 0)))
      (Json.mkObj [("Unhandled",toJson [0,0])])
    rejected ("(" ++ send ++ ").run.finish.run") ((chain (request b)).apply (.dot (scope 0)))
      (Json.mkObj [("Unknown",.str "run")])
    let both := "(if " ++ toString b ++ ": ask::choose true else: other::choose false)"
    let input : Source 0 := .action (.casesOf (.lit (.bit b))
      (.cons (.bit true) (request true) none
        (.cons (.bit false) (.send (raw ⟨1,0⟩) false) none .nil)))
    rejected (both ++ ".finish") (input.apply (.dot (scope 1)))
      (Json.mkObj [("Ambiguous",.str "finish")])
    recursive ("(ask::finish " ++ both ++ ").finish")
      ((input.apply (.explicit finish)).apply (.dot (scope 1))) 80

end Methods

def cases : IO Unit := do
  Methods.compare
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
