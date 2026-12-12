import Fresh.FoldImage
import Fresh.RecursiveExport

/-! Compare the image and the result of an entire local scope with
    Rust's path starting from surface syntax and the Yulang prelude. -/
namespace Fresh.Effect.Fold.Local.Export
open Lean (Json toJson)
open Branch.FieldScalar Mono.Export

def ops : Ops 1 := ⟨raw ⟨1,0⟩,raw ⟨1,1⟩,raw ⟨0,0⟩,by decide,by decide⟩

def initial : ScalarValue → String
  | .int i => toString i
  | .bit b => toString b

def stmt : Body → String
  | .arg => "&alias.run (\\x -> x)\n"
  | .int i => "&r = " ++ toString i ++ "\n"
  | .bit b => "&alias.run \\_ -> " ++ toString b ++ "\n"

def program (x : ScalarValue) (bs : List Body) :=
  "my $r = " ++ initial x ++ "\nmy &alias = &r\n" ++
  String.join (bs.map stmt) ++ "$alias"

def sample (x : ScalarValue) (bs : List Body) (target : Interval.Named.Term) : IO Unit := do
  let image := generate ops bs 0 x.kind target [] (fun _ => .covariant)
  let ty := Interval.Export.termJson (Interval.Named.lower (fun _ => .covariant) target)
  IO.println (Json.mkObj [
    ("source",toJson (program x bs)),("target",ty),
    ("image",toJson (image.map imageJson)),
    ("value",valueJson (final x bs).toValue)]).compress

def cases : IO Unit := do
  let terms : List Body := [.arg,.int 42,.bit true]
  let mut lists : List (List Body) := [[]]
  for _ in [:3] do
    lists := [] :: terms.flatMap fun b => lists.map (b :: ·)
  for x in [ScalarValue.int 7,.bit false] do
    for target in [Interval.Named.Tree.any,.atom .int,.atom .bool] do
      for bs in lists do sample x bs target

end Fresh.Effect.Fold.Local.Export

def main := Fresh.Effect.Fold.Local.Export.cases
