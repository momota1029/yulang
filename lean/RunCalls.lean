import Fresh.EscapeBound
import Fresh.HandlerExport

/-! Send resolved operands even when Lean rejects the call. Compare the
    entire source trace, replaying each suspension at several replies. -/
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

def sample : Nat → Run n → State n → IO Json
  | 0, _, _ => throw (IO.userError "unexpected request depth")
  | depth+1,t,q => do
    match t, observe 256 q with
    | .ret (some v), some (.done (some w)) =>
      unless v = w do throw (IO.userError "wrong value")
      return Machine.Export.tag "Return" (value v)
    | .ask o x k, some (.ask p y c r) =>
      unless o = p ∧ x = y do throw (IO.userError "wrong request")
      let mut next := #[]
      for i in [0,7] do
        let child ← sample depth (k i) (c,Machine.Seg.resume {} r i)
        next := next.push (toJson (i,child))
      return Machine.Export.tag "Request" (.arr #[mark o,toJson (x != 0),.arr next])
    | _, _ => throw (IO.userError "evaluation failed")

def program (fs : List (Source 1)) (x : Term 1) : IO Unit := do
  let t := fs.foldr Expr.apply (.eval x)
  let input := Json.mkObj [("functions",toJson (fs.map source)),("argument",instr (Machine.emit x))]
  let expected ← match t.compile with
    | none => Pure.pure Json.null
    | some (s,p) => do
      let trace ← sample 12 t.run (enter [] p)
      Pure.pure (Json.mkObj [("summary",summary s),("trace",trace)])
  IO.println (Json.mkObj [("input",input),("expected",expected)]).compress

def op : Mark 1 := raw ⟨1,0⟩
def other : Mark 1 := raw ⟨2,0⟩
def hidden : Mark 1 := ⟨op.key,fun _ => -1⟩

def cases : IO Unit := do
  let id : Source 1 := ⟨.lit (.int 0),.hidden,[],.var 0⟩
  let k : Term 1 := .resumeVar 0 0
  let send : Term 1 := .send op true
  let tagged : Term 1 := .tagged "answer" send
  let test : Term 1 := .isZero (.send other false)
  let handler : Term 1 := .handle tagged root .glob
    (.cons op.key none (.bind (.send other false) k) (some test)
      (.cons op.key none (.resume 0 7) none .nil)) .nil
  let matchTag : Term 1 := .casesOf handler
    (.cons (.tag "answer" .bind) (.var 0) none .nil)
  let use : Source 1 := ⟨tagged,.only [1],[⟨op,none,k⟩],.var 1⟩
  for x in [matchTag,handler,.isZero (.lit (.bit true)),.resumeVar 0 0,
      .casesOf test (.cons (.bit true) send none .nil)] do
    program [] x
    program [use] x
  for b in [false,true] do
    for action in [Term.bind (.send hidden b) (.send op b), .send op b, .lit (.int 4),
        .bind (.send op b) tagged] do
      for body in [k,.bind k (.resumeVar 0 1),.var 1,.tagged "arg" (.var 0),
          .bind (.send other b) (.resumeVar 0 0),.resumeVar 0 1] do
        let f := { use with action, rules := [⟨op,some true,body⟩,⟨op,none,k⟩] }
        for arg in [Term.lit (.int 8),.lit (.bit b),.send other b] do
          program [id,f,id] arg
        program [{f with permit := .hidden}] (.lit (.int 4))
        program [{f with rules := [⟨op,some true,body⟩]}] (.lit (.int 4))
  program [use,use] matchTag
  program [id,{id with normal := .var 1}] (.lit (.int 5))

end Fresh.Effect.Branch.Escape.Export

def main : IO Unit := Fresh.Effect.Branch.Escape.Export.cases
