import Fresh.CallExport

namespace Fresh.Effect.Branch.Escape.Export
open Lean (Json toJson)
open Machine.Export

def probe (q : State n) : Option (Probe n (State n)) :=
  match observe 256 q with
  | some (.done (some v)) => some (.done v)
  | some (.ask o x c r) => some (.ask o x fun i => (c,Machine.Seg.resume {} r i))
  | _ => none

def program (fs : List (Source 1)) (x : Term 1) : IO Unit := do
  let t := fs.foldr Expr.apply (.eval x)
  let input := Json.mkObj [("functions",toJson (fs.map source)),("argument",instr (Machine.emit x))]
  let expected ← match t.compile with
    | none => Pure.pure Json.null
    | some (s,p) => do
      let trace ← sample probe 12 t.run (enter [] p)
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
