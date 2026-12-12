import Fresh.ScalarCompiler
import Fresh.IntervalExport

/-! Generate test inputs for yu-core from inference. Expected values
    come from the typed source interpreter, before erasure or relocation.
    Integers are decimal strings to avoid narrowing through JSON numbers. -/

namespace Fresh.Mono.Export
open Fresh.Effect.Branch.Regular.Nested.Args.Source
open Link Link.Rec
open Lean (Json toJson)

def tag (key : String) (value : Json) := Json.mkObj [(key,value)]

def operandJson : Operand → Json
  | .input => .str "Input"
  | .pred => .str "Pred"
  | .const n => tag "Const" (.str (toString n))

def instrJson : Instr → Json
  | .ret a => tag "Ret" (operandJson a)
  | .call i a => tag "Call" (.arr #[toJson i,operandJson a])
  | .chain i j a => tag "Chain" (.arr #[toJson i,toJson j,operandJson a])

def codeJson : Code → Json
  | .one a => tag "One" (instrJson a)
  | .ifZero a b => tag "IfZero" (.arr #[instrJson a,instrJson b])

def entryJson : Entry → Json
  | .intInt i => tag "IntInt" (toJson i)
  | .intBool i => tag "IntBool" (toJson i)
  | .boolInt i => tag "BoolInt" (toJson i)
  | .boolBool i => tag "BoolBool" (toJson i)

def imageJson (m : Image) := Json.mkObj [
  ("code",toJson (m.code.map fun d => (d.1,codeJson d.2))),
  ("entries",toJson (m.entries.map entryJson))]

open Interval

-- Both the plan and the drafts use indices in the same list of
-- type expressions. Equal expressions always get the first index.
def dotJson (types : List Named.Term) (d : Scc.Dot) : Except String Json := do
  let .var slot := d.receiver | throw "unexpected receiver"
  let some id := types.findIdx? (fun a => decide (a = d.arg)) | throw "unknown argument"
  return Json.mkObj [("producer",toJson d.site.recv),("key",toJson d.site.key),
    ("argument_type",toJson id),("slot",toJson slot)]

def partJson (types : List Named.Term) : Part → Except String Json
  | .ready i => pure (tag "Ready" (instrJson i))
  | .pending d a => do return tag "Pending" (.arr #[← dotJson types d,operandJson a])

def assembly (ds : Definitions) (plan : Scc.Plan) (m : Image) : Except String Json := do
  let types := plan.map (·.1.arg)
  let part := partJson types
  let drafts ← m.code.mapM fun (i,_) => do
    let draft ← match sketch ds i with
      | .one a => pure (tag "One" (← part a))
      | .ifZero a b => pure (tag "IfZero" (.arr #[← part a,← part b]))
    return (i,draft)
  let picks ← plan.mapM fun (d,a) => do
    return Json.mkObj [("caller",toJson d.site.caller),("dot",← dotJson types d),
      ("target",toJson a.target)]
  return Json.mkObj [("drafts",toJson drafts),("plan",toJson picks)]

def valueJson : Value → Json
  | .bit b => tag "Bit" (toJson b)
  | .num i => tag "Num" (.str (toString i))

def outcomeJson : Outcome Value → Json
  | .ok v => tag "Ok" (valueJson v)
  | .stuck => .str "Stuck"
  | .timeout => .str "Timeout"

def expression : Term → Json
  | .num _ | .add .. => .str "Int"
  | .bit _ | .zero _ => .str "Bool"
  | .var i => tag "Var" (toJson i)
  | .bind i a b => tag "Bind" (.arr #[toJson i,expression a,expression b])

def statements {fs} : Uses fs → List Json
  | .result _ => []
  | .letVal i a b => tag "Let" (.arr #[toJson i,expression a]) :: statements b
  | .call i _ _ b | .apply i _ _ b => tag "Unknown" (toJson i) :: statements b
  | .invoke i j a b => tag "Invoke" (.arr #[toJson i,toJson j,expression a]) :: statements b

-- The recursive source fragment has only covariant constructors.
-- Export formulas once. Each Rust query instantiates its own locals.
def exportJson (e : Rec.Module) (x : Scc.Output) :=
  let formula (p : LetPoly.Formula) := toJson
    ((Center.compile x.exports.variance p.clauses).map fun (a,b) =>
      (Interval.Export.termJson a,Interval.Export.termJson b))
  let signatures := e.defs.names.eraseDups.map fun i =>
    (toString i,formula (x.exports.get i))
  Json.mkObj [("required",formula x.exports.required),("signatures",Json.mkObj signatures),
    ("invariant",Json.arr #[])]

def localAccepts (e : Rec.Module) (r : Route) : Bool :=
  match e.block.lower r with
  | .ready (q,_) => q.infer.isSome
  | _ => false

-- The reference search is finite only for the small examples in this
-- driver. The Rust solver receives the schemes, not their query answers.
def searchJson (e : Rec.Module) (x : Scc.Output) : Json :=
  let entryList (r : Route) := r.map fun d => entryJson (specialize d.1 d.2)
  let choices := e.body.routes
  let singleton := e.block.targets.eraseDups.flatMap fun i =>
    signatures.map fun s => [(i,s)]
  let prefixes := choices.flatMap fun r =>
    (List.range (r.length+1)).map (fun n => r.take n)
  let queries := (singleton ++ prefixes).eraseDups.map fun r => (entryList r,available x r)
  let clients := choices.filter (localAccepts e)
  let expected := match e.block.prediction x with
    | .ambiguous => Json.str "Ambiguous"
    | .impossible => Json.str "Impossible"
    | .fixed r => tag "Fixed" (toJson (entryList r))
  Json.mkObj [("body",toJson (statements e.body)),("exports",exportJson e x),
    ("prediction",expected),("queries",toJson queries),
    ("clients",toJson (clients.reverse.map entryList))]

def casesFor (e : Rec.Module) : IO Unit := do
  let some p := compileSelected e | throw (IO.userError "unexpected rejection")
  let some r := e.block.firstResult | throw (IO.userError "missing inference result")
  let image := p.image
  let loaded := image.load
  let mut cases := #[]
  for (entry,idx) in image.entries.zipIdx do
    let inputs : List Value := match entry with
      | .intInt _ | .intBool _ => [.num (-2),.num 0,.num 1,.num 4,.num (2^160)]
      | .boolInt _ | .boolBool _ => [.bit false,.bit true]
    for v in inputs do
      for depth in [0,1,2,3,4,5,8,9,12] do
        let expected := e.defs.implementation r.group.plan depth entry.target v
        if loaded.run idx depth v != expected then
          throw (IO.userError s!"source and target differ at entry {idx}, depth {depth}")
        cases := cases.push (.arr #[toJson idx,toJson depth,valueJson v,outcomeJson expected] : Json)
  let input ← IO.ofExcept (assembly e.defs r.group.plan image)
  IO.println (tag "Emit" (Json.mkObj [("assembly",input),("search",searchJson e r.group),
    ("image",imageJson image),("cases",.arr cases)])).compress

def rejects (e : Rec.Module) : IO Unit := do
  let some x := Scc.Online.infer e.defs.group | throw (IO.userError "invalid recursive group")
  unless (compileSelected e).isNone && e.infer.isEmpty do
    throw (IO.userError "unexpected acceptance")
  IO.println (tag "Reject" (searchJson e x)).compress

def viaMethod : Rec.Module := {
  defs := {
    names := [0,1,2,3,4]
    param := fun
      | 0 => .plain (.atom .int)
      | 1 => .plain (.var 7)
      | 2 => .method "box" "next" (.var 9)
      | 3 => .plain (.var 12)
      | _ => .method "inner" "wrap" (.var 13)
    body := fun
      | 0 => .ifZero (.ret (.lit (.num 42))) (.dot 1 "next" 10 .dec)
      | 1 => .one (.dot 3 "wrap" 14 .input)
      | 2 => .one (.call 0 (.unpack "box" 11))
      | 3 => .one (.ret (.pack "inner" .input))
      | _ => .one (.ret (.pack "box" (.unpack "inner" 15))) }
  fns := []
  body := .invoke 4 0 (.num 2) (.result 4) }

def identity : Rec.Module := {
  defs := {
    names := [17]
    param := fun _ => .plain (.var 7)
    body := fun _ => .one (.ret .input) }
  fns := []
  body := .invoke 4 17 (.bit true) (.invoke 5 17 (.num 3) (.result 5)) }

def constant (v : Value) (arg : Term) : Rec.Module :=
  { identity with
    defs := {identity.defs with body := fun _ => .one (.ret (.lit v))}
    body := .invoke 4 17 arg (.result 4) }

end Fresh.Mono.Export

open Fresh.Mono.Export in
def main : IO Unit := do
  casesFor viaMethod
  casesFor Fresh.Mono.Export.identity
  casesFor (constant (.num (-(2^200))) (.bit true))
  casesFor (constant (.bit true) (.num 3))
  let one := constant (.num 0) (.num 3)
  casesFor {one with defs := {one.defs with body := fun _ => .one (.call 17 .input)}}
  casesFor {Fresh.Mono.Export.identity with
    body := .letVal 4 (.bit true) (.invoke 5 17 (.var 4)
      (.invoke 6 17 (.bind 4 (.num 3) (.var 4)) (.result 6)))}
  let pair := Fresh.Mono.Export.identity
  rejects {pair with defs := {pair.defs with captured := [7]}}
  rejects {pair with body := .invoke 4 23 (.bit true) (.result 4)}
  rejects {pair with body := .invoke 4 17 (.zero (.bit true)) (.result 4)}
