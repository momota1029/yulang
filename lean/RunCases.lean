import Fresh.CaseImage
import Fresh.RecursiveExport

/-! Surface programs and their expected closed images, returned values
    and terminal messages. An absent result denotes a typing failure. -/
namespace Fresh.Effect.Branch.CaseTable.Export
open Lean (Json toJson)
open Interval Fold.Local Mono.Export

def showValue : ScalarValue → String
  | .int i => toString i
  | .bit b => toString b

def body : Action → String
  | .payload => "x"
  | .arg _ => "fallback"
  | .lit x => showValue x
  | .abort msg => "builtin::abort \"" ++ msg ++ "\""

def report (src : String) (f : Definition) (c : Call) : IO Unit := do
  let ty := Interval.Export.termJson (Named.lower (fun _ => .covariant) c.target)
  let expected := match generate f c [] (fun _ => .covariant), source f c with
    | none, _ => Json.null
    | some (.error _), some (.error msg) => Json.mkObj [("abort",toJson msg)]
    | some (.ok e), some (.ok x) => Json.mkObj [
        ("image",imageJson e.image),("input",valueJson e.input.toValue),("value",valueJson x.toValue)]
    | _, _ => Json.str "invalid lowering"
  IO.println (Json.mkObj [("source",toJson src),("target",ty),("expected",expected)]).compress

def cases : IO Unit := do
  let shared : List Action := [.arg 0,.lit (.int 0),.lit (.bit false),.abort "missing"]
  for target in [Named.Tree.any,.atom .int,.atom .bool] do
    for x in [ScalarValue.int 7,.bit true] do
      for a in shared do
        for b in Action.payload :: shared do
          let f : Definition := ⟨⟨0,1,[none,some 0]⟩,1,[⟨⟨0,1⟩,b⟩,⟨⟨0,0⟩,a⟩]⟩
          let src := "my choose v fallback = case v: just x -> " ++ body b ++
            ", nil -> " ++ body a ++ "\nchoose "
          report (src ++ "nil " ++ showValue x) f ⟨⟨0,0⟩,none,#[x],target⟩
          report (src ++ "(just " ++ showValue x ++ ") false") f
            ⟨⟨0,1⟩,some x,#[.bit false],target⟩
      let src := "enum choice 'a 'b = left 'a | right 'b | empty\n" ++
        "my take v = case v: choice::empty -> builtin::abort \"empty\", " ++
        "choice::right x -> x, choice::left x -> x\ntake "
      let f : Definition := ⟨⟨2,2,[some 0,some 1,none]⟩,0,
        [⟨⟨2,2⟩,.abort "empty"⟩,⟨⟨2,1⟩,.payload⟩,⟨⟨2,0⟩,.payload⟩]⟩
      report (src ++ "(choice::left " ++ showValue x ++ ")") f ⟨⟨2,0⟩,some x,#[],target⟩
      report (src ++ "(choice::right " ++ showValue x ++ ")") f ⟨⟨2,1⟩,some x,#[],target⟩
      report (src ++ "choice::empty") f ⟨⟨2,2⟩,none,#[],target⟩

end Fresh.Effect.Branch.CaseTable.Export

def main := Fresh.Effect.Branch.CaseTable.Export.cases
