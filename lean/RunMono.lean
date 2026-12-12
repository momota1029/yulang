import Fresh.RecursiveExport
import Fresh.ScalarCompact

/-! Generate test inputs for yu-core from inference. Expected values
    come from the typed source interpreter, before erasure or relocation.
    Integers are decimal strings to avoid narrowing through JSON numbers. -/

namespace Fresh.Mono.Export
open Fresh.Effect.Branch.Regular.Nested.Args.Source
open Link Link.Rec
open Lean (Json toJson)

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

def outcomeJson : Outcome Value → Json
  | .ok v => tag "Ok" (valueJson v)
  | .stuck => .str "Stuck"
  | .timeout => .str "Timeout"

def expression : Term → Json
  | .num i => tag "Literal" (valueJson (.num i))
  | .bit b => tag "Literal" (valueJson (.bit b))
  | .add a b => tag "Add" (.arr #[expression a,expression b])
  | .zero a => tag "Zero" (expression a)
  | .var i => tag "Var" (toJson i)
  | .bind i a b => tag "Bind" (.arr #[toJson i,expression a,expression b])

def statements {fs} : Uses fs → List Json
  | .result _ => []
  | .letVal i a b => tag "Let" (.arr #[toJson i,expression a]) :: statements b
  | .call i _ _ b | .apply i _ _ b => tag "Unknown" (toJson i) :: statements b
  | .invoke i j a b => tag "Invoke" (.arr #[toJson i,toJson j,expression a]) :: statements b

def reads : Term → List Nat
  | .num _ | .bit _ => []
  | .var i => [i]
  | .zero a => reads a
  | .add a b | .bind _ a b => reads a ++ reads b

def names {fs} : Uses fs → List Nat × Nat
  | .result i => ([],i)
  | .letVal _ a b | .invoke _ _ a b =>
    let (is,z) := names b
    (reads a ++ is,z)
  | .apply _ _ _ b | .call _ _ _ b => names b

def scalarJson : Scalar → Json
  | .int => .str "Int"
  | .bool => .str "Bool"

-- Export the finite restriction of the capture store to names
-- occurring in this client, including the final result name.
def clientJson (e : Rec.Module) :=
  let (is,z) := names e.body
  let captured := (z :: is).eraseDups.filterMap fun i =>
    (e.captured i).map fun v => (toString i,valueJson v)
  Json.mkObj [("body",toJson (statements e.body)),("result",toJson z),
    ("captured",Json.mkObj captured)]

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

def localType (e : Rec.Module) (r : Route) : Except String Json := do
  let .ready (q,_) := e.block.lower r | return .null
  let some a := q.infer | return .null
  match a.types.output.val with
  | 0 => return scalarJson .int
  | 1 => return scalarJson .bool
  | _ => throw "unexpected non-scalar result"

-- Compare the entire declared capture set, including slots unused
-- in the client. Keep successful empty assignments distinct from rejection.
def captureJson (ds : Definitions) (w : Named.Env) :=
  toJson (ds.captured.eraseDups.map fun i =>
    (i,Interval.Export.termJson (Refine.I.rigid (Center.encode ds.group.variance (w i)))))

-- Only small examples supply additional exhaustive cross-checks.
-- Neither reference table is an input of the Rust inference algorithm.
def searchJson (e : Rec.Module) (x : Scc.Output) (exhaustive : Bool) : Except String Json := do
  unless e.fns.isEmpty do throw "expected a scalar client"
  let entryList (r : Route) := r.map fun d => entryJson (specialize d.1 d.2)
  let choices := if exhaustive then e.body.routes else []
  let singleton := e.block.targets.eraseDups.flatMap fun i =>
    signatures.map fun s => [(i,s)]
  let prefixes := choices.flatMap fun r =>
    (List.range (r.length+1)).map (fun n => r.take n)
  let queries := (singleton ++ prefixes).eraseDups.map fun r =>
    (entryList r,(x.exports.solve (requests r)).map (captureJson e.defs))
  let checks ← choices.mapM fun r => do pure (entryList r,← localType e r)
  let expected := match e.block.prediction x with
    | .ambiguous => Json.str "Ambiguous"
    | .impossible => Json.str "Impossible"
    | .fixed r => tag "Fixed" (toJson (entryList r))
  return Json.mkObj [("definitions",definitionsJson e.defs),
    ("client",clientJson e),("exports",exportJson e x),
    ("prediction",expected),("queries",toJson queries),
    ("checks",toJson checks)]

def compileClient : Rec.Module → Option ScalarProgram
  | ⟨ds,[],b,s⟩ => Compact.compile ds s b
  | _ => none

def casesFor (e : Rec.Module) (exhaustive := true) : IO Unit := do
  let some p := compileClient e | throw (IO.userError "unexpected rejection")
  let some r := e.block.selectResult | throw (IO.userError "missing inference result")
  let image := p.program.image
  let loaded := image.load
  let depths := [0,1,2,3,4,5,8,9,12]
  let mut runs := #[]
  for depth in depths do
    let expected ← match e.run r depth with
      | .done (some (.scalar v)) => pure (Outcome.ok v)
      | .done none => pure .timeout
      | _ => throw (IO.userError "unexpected source failure or effect")
    if p.run depth != expected then
      throw (IO.userError s!"source and target clients differ at depth {depth}")
    runs := runs.push (toJson (depth,outcomeJson expected))
  let mut cases := #[]
  for (entry,idx) in image.entries.zipIdx do
    let inputs : List Value := match entry with
      | .intInt _ | .intBool _ => [.num (-2),.num 0,.num 1,.num 4,.num (2^160)]
      | .boolInt _ | .boolBool _ => [.bit false,.bit true]
    for v in inputs do
      for depth in depths do
        let expected := e.defs.implementation r.group.plan depth entry.target v
        if loaded.run idx depth v != expected then
          throw (IO.userError s!"source and target differ at entry {idx}, depth {depth}")
        cases := cases.push (.arr #[toJson idx,toJson depth,valueJson v,outcomeJson expected] : Json)
  let input ← IO.ofExcept (assembly e.defs r.group.plan image)
  let search ← IO.ofExcept (searchJson e r.group exhaustive)
  let output ← IO.ofExcept (localType e r.route)
  unless output == scalarJson p.output do throw (IO.userError "client type mismatch")
  IO.println (tag "Emit" (Json.mkObj [("assembly",input),("search",search),("output",output),
    ("witness",captureJson e.defs p.witness),
    ("image",imageJson image),("cases",.arr cases),("runs",.arr runs)])).compress

def rejects (e : Rec.Module) : IO Unit := do
  let some x := Scc.Online.infer e.defs.group | throw (IO.userError "invalid recursive group")
  unless (compileClient e).isNone && (compileSelected e).isNone && e.infer.isEmpty do
    throw (IO.userError "unexpected acceptance")
  IO.println (tag "Reject" (← IO.ofExcept (searchJson e x true))).compress

def invalid (ds : Definitions) : IO Unit := do
  unless (Fresh.Mono.resolve ds).result.isNone do
    throw (IO.userError "unexpected resolution")
  IO.println (tag "Invalid" (definitionsJson ds)).compress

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

def repeatCalls : Nat → Uses []
  | 0 => .result 5
  | n+1 => .invoke 4 17 (.bit true) (.invoke 5 17 (.num 3) (repeatCalls n))

def checkGroups : IO Unit := do
  let ds := {viaMethod.defs with
    names := [0,1,2]
    body := fun
      | 1 => .one (.ret (.pack "box" .input))
      | i => viaMethod.defs.body i}
  casesFor {viaMethod with defs := ds}
  casesFor {viaMethod with defs := {ds with body := fun
    | 0 => .ifZero (.dot 1 "next" 10 .input) (.dot 1 "next" 20 .dec)
    | i => ds.body i}}
  invalid {ds with names := [0,1]}
  invalid {ds with names := [0,1,2,3], param := fun
    | 3 => .method "box" "next" (.var 12)
    | i => ds.param i}
  invalid {ds with param := fun
    | 2 => .method "box" "next" (.atom .bool)
    | i => ds.param i}
  invalid {ds with names := [2]}
  invalid {ds with
    body := fun
      | 1 => .one (.call 1 .input)
      | i => ds.body i
    extra := fun _ => [.le (.var 10) (.app "box" (.atom .int))]}
  invalid {identity.defs with
    names := [1,2], captured := [7]
    extra := fun
      | 1 => [.same 7 8,.within 8 [.atom .int] []]
      | _ => [.within 7 [] [.atom .bool]]}

def lateUse : Rec.Module := {
  defs := {
    names := [17,18]
    param := fun
      | 18 => .plain (.atom .bool)
      | _ => .plain (.var 7)
    body := fun
      | 18 => .one (.ret .input)
      | _ => .one (.call 17 .input) }
  fns := []
  body := .invoke 4 17 (.num 1)
    (.letVal 5 (.bind 4 (.var 4) (.var 4))
      (.letVal 4 (.num 2) (.invoke 6 18 (.var 5) (.result 6)))) }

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
  casesFor {pair with body := repeatCalls 8} false
  casesFor {pair with
    captured := Fresh.Effect.Branch.Regular.Nested.Args.single 3 (.num 1)
    body := .invoke 4 17 (.zero (.add (.var 3) (.num 1))) (.result 3)}
  casesFor {pair with
    body := .letVal 4 (.num (2^192))
        (.invoke 5 17 (.add (.var 4) (.num (-1)))
          (.invoke 4 17 (.zero (.add (.var 5) (.num (1 - 2^192)))) (.result 4)))}
  rejects {pair with defs := {pair.defs with captured := [7]}}
  rejects {pair with body := .invoke 4 23 (.bit true) (.result 4)}
  rejects {pair with body := .invoke 4 17 (.zero (.bit true)) (.result 4)}
  rejects {pair with body := .invoke 4 17 (.num 1) (.result 10)}
  rejects {pair with body := .letVal 5 (.add (.num 0) (.bit true)) (.result 5)}
  checkGroups
  casesFor lateUse
  rejects {lateUse with
    body := .invoke 4 17 (.num 1)
      (.letVal 5 (.zero (.var 4)) (.invoke 6 18 (.var 4) (.result 6)))}
  casesFor {pair with
    defs := {pair.defs with captured := [7]}
    body := .invoke 4 17 (.bit true) (.result 4)}
  casesFor {lateUse with
    defs := {lateUse.defs with captured := [17]}
    body := .invoke 1 17 (.num 0) (.invoke 2 17 (.num 1) (.invoke 3 18 (.var 2) (.result 1)))}
  -- Retain a nested type that depends on the chosen identity instance,
  -- and one ambient variable unconstrained by any declaration.
  let nested : Fresh.Interval.Named.Term := .app "box" (.arr (.var 7) (.atom .bool))
  casesFor {pair with
    defs := {pair.defs with
      captured := [91,7,101]
      extra := fun _ => [.within 91 [nested] [nested]]}
    body := .invoke 4 17 (.num 1) (.result 4)}
