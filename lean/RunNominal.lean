import Fresh.CallExport
import Fresh.NominalBound

/-! Exercise the same resolved case in Lean and Rust, including
    rejected declarations and requests from each evaluation stage. -/
namespace Fresh.Effect.Branch.Nominal.Export
open Lean (Json toJson)
open Machine.Export
open Escape.Export (Probe sample summary source)
variable {n : Nat}

def key (k : Key) := Json.mkObj [("owner",toJson k.owner),("tag",toJson k.tag)]

def subject : Subject n → Json
  | .null k => Machine.Export.tag "Null" (key k)
  | .data k x => Machine.Export.tag "Data" (toJson (key k,instr (Machine.emit x)))
  | .fn k f => Machine.Export.tag "Fn" (toJson (key k,source f))
  | .branch t a b => Machine.Export.tag "Branch"
    (.arr #[instr (Machine.emit t),subject a,subject b])

def body : Body n → Json
  | .ignore x => Machine.Export.tag "Ignore" (instr (Machine.emit x))
  | .read x => Machine.Export.tag "Read" (instr (Machine.emit x))
  | .call x => Machine.Export.tag "Call" (instr (Machine.emit x))

def probe (q : Step n) : Option (Probe n (Step n)) :=
  match observe 256 q with
  | some (.done (some v)) => some (.done v)
  | some (.ask o x c r) => some (.ask o x (resume c r))
  | _ => none

def program (d : Decl) (t : Subject 1) (rows : Rows 1) : IO Unit := do
  let x := Source.mk d t rows
  let decl := Json.mkObj [("owner",toJson d.owner),("arity",toJson d.arity),("layout",toJson d.layout)]
  let arms := rows.map fun r => Json.mkObj [("key",key r.key),("body",body r.body)]
  let input := Json.mkObj [("decl",decl),("subject",subject t),("rows",toJson arms)]
  let expected ← match x.compile with
    | none => Pure.pure Json.null
    | some (s,p) => do
      let trace ← sample probe 12 x.run (start p)
      Pure.pure (Json.mkObj [("summary",summary s),("trace",trace)])
  IO.println (Json.mkObj [("input",input),("expected",expected)]).compress

def cases : IO Unit := do
  let nilKey : Key := ⟨4,0⟩
  let justKey : Key := ⟨4,1⟩
  let opt : Decl := ⟨4,1,[none,some 0]⟩
  let op : Mark 1 := raw ⟨1,0⟩
  let other : Mark 1 := raw ⟨2,0⟩
  let hidden : Mark 1 := ⟨op.key,fun _ => -1⟩
  let send := Term.send other true
  let test := Term.isZero send
  let num : Term 1 := .lit (.int 42)
  let empty : Subject 1 := .null nilKey
  let just := Subject.data justKey num
  let read : Rows 1 := [⟨nilKey,.ignore (.lit (.int 0))⟩,⟨justKey,.read (.var 0)⟩]
  let f : Escape.Source 1 := ⟨.bind (.send hidden false) (.send op true),.glob,
    [⟨op,none,.bind send (.resumeVar 0 1)⟩],.var 1⟩
  let fn := Subject.fn justKey f
  for subj in [empty,just,.data justKey send,.branch test (.data justKey send) empty,
      .branch test (.branch test just empty) (.data justKey test),
      .branch test fn just,fn,.null justKey,.data nilKey send,.data ⟨3,1⟩ num,
      .branch num just empty] do
    for rows in [read,read.tail,⟨justKey,.ignore send⟩::read,⟨justKey,.read (.var 1)⟩::read,
        [⟨nilKey,.ignore send⟩,⟨justKey,.ignore num⟩],
        [⟨nilKey,.ignore num⟩,⟨justKey,.call send⟩],
        [⟨nilKey,.read num⟩,⟨justKey,.call send⟩],⟨⟨3,0⟩,.ignore num⟩::read] do
      program opt subj rows
  for i in [0,1,2] do
    let pair : Decl := ⟨4,2,[some i,some 0]⟩
    for arg in [num,send,test] do
      for x in [fn,.branch test fn (.fn nilKey {f with action := num}),
          .branch test fn (.data nilKey num),.data justKey (.lit (.bit true))] do
        for b in [Body.call arg,.ignore arg,.read (.isZero (.var 0))] do
          program pair x [⟨nilKey,b⟩,⟨justKey,.call send⟩]

end Fresh.Effect.Branch.Nominal.Export

def main : IO Unit := Fresh.Effect.Branch.Nominal.Export.cases
