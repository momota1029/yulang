import Fresh.EffectMethodWork
import Lean.Data.Json

/-! Exercise Rust lookup on the signed slots of real residual rows.
    Include empty slots. Only Lean computes the expected selection. -/
namespace Fresh.Effect.Dot.Export
open Lean (Json toJson)
open Yulang.Methods (Selection)

def tagged (key : String) (value : Json) := Json.mkObj [(key,value)]

def direct : Direct → Json
  | .field => .str "Field"
  | .member p d => tagged "Member" (toJson (p,d))

def target : Target → Json
  | .direct hit => tagged "Direct" (direct hit)
  | .role p d => tagged "Role" (toJson (p,d))
  | .effect p d => tagged "Effect" (toJson (p,d))
  | .requireField => .str "RequireField"

def result : Selection Target → Json
  | .missing => .str "Missing"
  | .ambiguous => .str "Ambiguous"
  | .unique t => tagged "Unique" (target t)

abbrev Entries := List ((Nat × Nat) × Nat)

def roles : Entries := [((1,4),74),((2,4),75),((2,5),76)]
def effects : Entries := [((7,4),92),((8,4),92),((8,5),93),((9,4),94)]

def lookup (xs : Entries) (p i : Nat) := xs.lookup (p,i)

def sample (x : Groups 2) (z : Place 2) : IO Unit := do
  let pos := fun f : Fin 2 → Int => [f 0,f 1]
  let slots := x.support.map fun p => Json.mkObj [
    ("parent",toJson p),("site",toJson (pos (z p))),
    ("occurrences",toJson ((x.slot p).map fun u => pos u.weight))]
  for receiver in [none,some [],some [.field],some [.member 1 3,.member 1 3],
      some [.member 1 3,.field]] do
    for rs in [[],[1],[2,1],[1,2,1],[2,2]] do
      for i in [4,5,6] do
        let s : Site := ⟨i,receiver,⟨rs,lookup roles⟩,lookup effects⟩
        IO.println (tagged "Row" (Json.mkObj [
          ("name",toJson i),("receiver",toJson (receiver.map (List.map direct))),
          ("roles",toJson rs),("role_methods",toJson roles),("effect_methods",toJson effects),
          ("slots",toJson slots),("visible",toJson (parents x z)),
          ("expected",result (s.resolve (parents x z)))])).compress

def headJson : Block.Head → Json
  | .known p => tagged "Known" (toJson p)
  | .tail i => tagged "Tail" (toJson i)

def member (m : Block.Member) := Json.mkObj [
  ("name",toJson m.name),("heads",toJson (m.heads.map headJson)),
  ("calls",toJson m.calls),("annotation",toJson m.annotation)]

def block (ds : List Block.Member) : IO Unit := do
  let s : Site := ⟨4,none,⟨[],lookup roles⟩,lookup effects⟩
  let facts := Block.snapshot ds
  let expected := if Block.validate ds then some (ds.map fun d =>
    Json.mkObj [("owner",toJson d.name),
      ("heads",toJson ((Block.read facts d.name).eraseDups.map headJson)),
      ("target",result (s.resolve (Site.known facts d.name)))]) else none
  IO.println (tagged "Block" (Json.mkObj [
    ("members",toJson (ds.map member)),("effect_methods",toJson effects),
    ("name",toJson s.name),("expected",toJson expected)])).compress

def blocks : IO Unit := do
  for heads in [[],[Block.Head.tail 7],[.known 7],[.known 7,.known 7,.tail 8],
      [.known 7,.known 8],[.known 10,.tail 8]] do
    for ann in [none,some [],some [7],some [8,7]] do
      for calls in [[],[0],[0,42]] do
        let ds := [Block.Member.mk 0 [] [3] ann,⟨3,heads,calls,none⟩,
          ⟨42,[.known 8,.tail 7],[3],none⟩]
        block ds
        block ds.reverse

def cases : IO Unit := do
  blocks
  let z := home 2
  let inner := z.entered 0 (.only [7])
  let a := Groups.one z ⟨7,[.var 10],1⟩
  let b := a.merge (Groups.one z ⟨7,[.var 11],2⟩)
  let c := Groups.one z ⟨8,[],1⟩
  let d := b.merge c
  let e := d.merge (Groups.one inner ⟨9,[.var 12],0⟩)
  for x in [Groups.empty,a,b,c,d,c.merge b,e,
      a.subtract z ⟨7,1⟩ .total,b.subtract z ⟨7,1⟩ .total,
      d.subtract z ⟨8,1⟩ (.partialArm fun _ => true),d.subtract z ⟨8,1⟩ .total] do
    for site in [z,inner,inner.entered 1 .hidden,fun _ i => if i = 1 then 1 else 0] do
      sample x site

end Fresh.Effect.Dot.Export

def main : IO Unit := Fresh.Effect.Dot.Export.cases
