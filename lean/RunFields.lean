import Fresh.FieldProjection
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
            IO.println (Json.mkObj [
              ("accepts",bound t.accepts),("emits",bound t.emits),
              ("actual",row actual),
              ("rigid",toJson ((body t.accepts actual).check t.emits)),
              ("projected",toJson ((t.project actual).map row))]).compress

end Fresh.Effect.Branch.Open.Export

def main := Fresh.Effect.Branch.Open.Export.cases
