import Fresh.CaseInstances
import Fresh.RecursiveExport

/-! Several uses of the same definition, with ambient constraints only.
    The oracle computes both the common witness and the available code. -/
namespace Fresh.Effect.Branch.CaseTable.Instances.Export
open Lean (Json toJson)
open Interval Mono.Export

def choose : Definition :=
  ⟨⟨0,1,[none,some 0]⟩,1,[⟨⟨0,0⟩,.arg 0⟩,⟨⟨0,1⟩,.payload⟩]⟩

abbrev Slots := Nat × Nat × Nat

def site (s : Slots) : Site := ⟨fun _ => .var s.1,fun _ => .var s.2.1,.var s.2.2⟩

def ty (t : Named.Term) := Interval.Export.termJson (Named.lower (fun _ => .covariant) t)

def sample (uses : List Slots) (bounds : List (Named.Term × Named.Term)) : IO Unit := do
  let sites := uses.map site
  let base := bounds.map fun (a,b) => Center.Clause.le a b
  let expected := (Instances.infer choose sites base (fun _ => .covariant)).map fun ρ =>
    sites.map fun s => (profile ρ choose s).map fun p => imageJson (emit choose p).body.code
  let ids := uses.map fun (a,b,t) => [a,b,t]
  IO.println (Json.mkObj [
    ("source",toJson "my choose v fallback = case v: nil -> fallback, just x -> x"),
    ("sites",toJson ids),("bounds",toJson (bounds.map fun (a,b) => (ty a,ty b))),
    ("expected",toJson expected)]).compress

def cases : IO Unit := do
  let targets : List Named.Term := [.atom .int,.atom .bool,.atom .str,.any]
  for a in targets do
    for b in targets do
      for second in [(3,4,5),(0,4,5),(3,1,5),(3,4,2),(0,1,2)] do
        let sites := [(0,1,2),second,(0,1,6)]
        let base := [(Named.Tree.var 2,a),(.var 5,b)]
        sample sites base
        sample sites ((.atom .int,.var 0)::base)
        sample sites ((.atom .bool,.var 1)::base)

end Fresh.Effect.Branch.CaseTable.Instances.Export

def main := Fresh.Effect.Branch.CaseTable.Instances.Export.cases
