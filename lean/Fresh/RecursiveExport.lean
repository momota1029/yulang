import Fresh.ScalarExecute
import Fresh.IntervalExport

/-! Send recursive source syntax to the Rust checker independently of
    the plan, projected bounds and erased bodies produced by Lean. -/
namespace Fresh.Mono.Export
open Fresh.Effect.Branch.Regular.Nested.Args.Source
open Link Link.Rec Fresh.Interval
open Lean (Json toJson)

def tag (key : String) (value : Json) := Json.mkObj [(key,value)]

def valueJson : Value → Json
  | .bit b => tag "Bit" (toJson b)
  | .num i => tag "Num" (.str (toString i))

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

private def ty (t : Named.Term) :=
  Interval.Export.termJson (Named.lower (Center.direction Rec.variance) t)

private def clause : Center.Clause → Json
  | .le a b => tag "Le" (.arr #[ty a,ty b])
  | .same i j => tag "Same" (.arr #[toJson i,toJson j])
  | .within i lo hi => tag "Within" (.arr #[toJson i,toJson (lo.map ty),toJson (hi.map ty)])

private def param : Scc.Parameter → Json
  | .plain t => tag "Plain" (ty t)
  | .method k name t => tag "Method" (.arr #[toJson k,toJson name,ty t])

private def arg : Rec.Arg → Json
  | .input => .str "Input"
  | .lit v => tag "Literal" (valueJson v)
  | .dec => .str "Dec"
  | .pack k a => tag "Pack" (.arr #[toJson k,arg a])
  | .unpack k i => tag "Unpack" (.arr #[toJson k,toJson i])

private def action : Rec.Action → Json
  | .ret a => tag "Ret" (arg a)
  | .call i a => tag "Call" (.arr #[toJson i,arg a])
  | .dot i name slot a => tag "Dot" (.arr #[toJson i,toJson name,toJson slot,arg a])

private def body : Rec.Body → Json
  | .one a => tag "One" (action a)
  | .ifZero a b => tag "IfZero" (.arr #[action a,action b])

def definitionsJson (ds : Definitions) :=
  let decls := ds.names.eraseDups.map fun i => (toString i,Json.mkObj [
    ("param",param (ds.param i)),("body",body (ds.body i)),
    ("extra",toJson ((ds.extra i).map clause))])
  Json.mkObj [("names",toJson ds.names),("captured",toJson ds.captured),
    ("declarations",Json.mkObj decls)]

end Fresh.Mono.Export
