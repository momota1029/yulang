import Fresh.FieldScalar
import Fresh.HandlerExport

/-! Check both polarities of a field signature, with repeated marks,
    independent row variables and one protected occurrence. -/
namespace Fresh.Effect.Branch.Open.Export
open Lean (Json toJson)

def row (r : Events 1) := toJson (r.map Machine.Export.mark)

def bound (b : Bound 1) := Json.mkObj [
  ("fixed",row b.fixed),("params",toJson b.params)]

def body (b : Bound 1) (mask : Events 1) : Eff 1 :=
  .without mask (b.params.foldl (fun e i => .plus e (.var i))
    (.fixed (b.fixed.map fun o => ⟨o,[]⟩)))

def cases : IO Unit := do
  let a : Mark 1 := raw ⟨1,2⟩
  let b : Mark 1 := raw ⟨2,2⟩
  let h : Mark 1 := ⟨a.key,fun _ => -1⟩
  let rows := [[],[a],[h],[b,a,a]]
  let vars := [[],[0],[1],[1,0,1]]
  for xs in rows do
    for ys in rows do
      for ins in vars do
        for outs in vars do
          let t : Transfer 1 := ⟨⟨xs,ins⟩,⟨ys,outs⟩⟩
          for actual in rows do
            IO.println (Machine.Export.tag "Rows" (Json.mkObj [
              ("accepts",bound t.accepts),("emits",bound t.emits),
              ("actual",row actual),
              ("rigid",toJson ((body t.accepts actual).check t.emits)),
              ("projected",toJson ((t.project actual).map row))])).compress

open FieldScalar

def operand : Body → Json
  | .arg => .str "Input"
  | .int i => Machine.Export.tag "Int" (toJson i)
  | .bit b => Machine.Export.tag "Bit" (toJson b)

def callbacks : IO Unit := do
  let shapes : List (Base × String × Value) := [(.int,"Int",.int 9),(.bool,"Bool",.bit false)]
  let bodies : List Body := [.arg,.int 42,.bit true]
  let rows : Transfer 1 := ⟨⟨[],[0]⟩,⟨[],[0]⟩⟩
  for (a,an,x) in shapes do
    for (b,bn,_) in shapes do
      let site := fun (f : Body) => Site.mk f ⟨.atom a,.atom b⟩ rows
      for f in bodies do
        for g in bodies do
          let fs := [f,g,f]
          let cs := (fs.map site).flatMap Site.edges
          let ok := (Interval.Center.solve (fun _ => .covariant) cs).isSome
          let values := fs.map fun k => Machine.Export.value (k.eval x)
          IO.println (Machine.Export.tag "Callbacks" (Json.mkObj [
            ("input",toJson an),("output",toJson bn),("sample",Machine.Export.value x),
            ("bodies",toJson (fs.map operand)),("expected",if ok then toJson values else .null)])).compress

end Fresh.Effect.Branch.Open.Export

def main : IO Unit := do
  Fresh.Effect.Branch.Open.Export.cases
  Fresh.Effect.Branch.Open.Export.callbacks
