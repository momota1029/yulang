import Fresh.CaseDynamic
import Fresh.RecursiveExport

/-! Export one function at a time, then exercise its linked image
    repeatedly with different tags, payloads and invalid ABI calls. -/
namespace Fresh.Effect.Branch.CaseTable.Dynamic.Export
open Lean (Json toJson)
open Interval Fold.Local Mono.Export
open Regular.Nested.Args.Source.Link (Scalar)

def kind : Scalar → String
  | .int => "Int"
  | .bool => "Bool"

def sample (k : Scalar) (n : Nat) : ScalarValue :=
  match k with
  | .int => .int n
  | .bool => .bit (n % 2 == 0)

def body : Action → String
  | .payload => "x"
  | .arg _ => "fallback"
  | .lit (.int i) => toString i
  | .lit (.bit b) => toString b
  | .abort msg => "builtin::abort \"" ++ msg ++ "\""

def request (m : Executable) (c : Call) : Json :=
  let expected := match m.run true c with
    | none => Json.str "Invalid"
    | some (.error msg) => Mono.Export.tag "Abort" (toJson msg)
    | some (.ok (.ok x)) => Mono.Export.tag "Return" (valueJson x)
    | _ => Json.str "stuck"
  Json.mkObj [("owner",toJson c.key.owner),("tag",toJson c.key.tag),
    ("payload",toJson (c.value.map (valueJson ·.toValue))),
    ("args",toJson (c.args.map (valueJson ·.toValue))),("expected",expected)]

def report (left middle right : Action) (a b arg : Scalar) (target : Named.Term) : IO Unit := do
  let f : Definition := ⟨⟨2,2,[some 0,none,some 1]⟩,1,
    [⟨⟨2,2⟩,right⟩,⟨⟨2,0⟩,left⟩,⟨⟨2,1⟩,middle⟩]⟩
  let src := "enum choice 'a 'b = left 'a | empty | right 'b\n" ++
    "my choose v fallback = case v: choice::right x -> " ++ body right ++
    ", choice::left x -> " ++ body left ++ ", choice::empty -> " ++ body middle
  let p : Profile := ⟨#[a,b],#[arg],target⟩
  let program := Dynamic.generate f p [] (fun _ => .covariant)
  let ty := Interval.Export.termJson (Named.lower (fun _ => .covariant) target)
  let mut calls := #[]
  if let some output := program then
    let m := output.link
    for i in [0,7,2^63+5,2^64-1] do
      let x := sample a i
      let y := sample b (i+1)
      let args := #[sample arg (i+2)]
      for c in [Call.mk ⟨2,0⟩ (some x) args target,⟨⟨2,1⟩,none,args,target⟩,
          ⟨⟨2,2⟩,some y,args,target⟩] do
        calls := calls.push (request m c)
    let args := #[sample arg 9]
    for c in [Call.mk ⟨1,1⟩ none args target,⟨⟨2,3⟩,none,args,target⟩,
        ⟨⟨2,1⟩,some (.bit false),args,target⟩,⟨⟨2,2⟩,none,args,target⟩,
        ⟨⟨2,1⟩,none,#[],target⟩,⟨⟨2,1⟩,none,#[.bit true,.int 9],target⟩] do
      calls := calls.push (request m c)
  IO.println (Json.mkObj [("source",toJson src),("params",toJson (p.params.map kind)),
    ("args",toJson (p.args.map kind)),("target",ty),("calls",.arr calls),
    ("image",toJson (program.map (imageJson ·.body.code)))]).compress

def cases : IO Unit := do
  let stop := Action.abort "absent"
  for a in kinds do
    for b in kinds do
      for arg in kinds do
        for target in [Named.Tree.any,.atom .int,.atom .bool] do
          report .payload stop .payload a b arg target
          report stop (.arg 0) .payload a b arg target
          report (.arg 0) (.lit (.int 8)) stop a b arg target
          report (.lit (.bit true)) (.arg 0) .payload a b arg target
          report stop stop stop a b arg target

end Fresh.Effect.Branch.CaseTable.Dynamic.Export

def main := Fresh.Effect.Branch.CaseTable.Dynamic.Export.cases
