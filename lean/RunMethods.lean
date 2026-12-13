import Fresh.EffectMethodScc
import Fresh.RoleDemand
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

private def feedback (ds : List Block.Member) (ws : List Feedback.Watch) : IO Unit := do
  let r := Feedback.run ds ws
  let final := Feedback.rows ds r.plan
  let facts := Block.snapshot final
  let chosen := r.plan.map fun (w,p,d) => (w.slot,(p,d))
  let verdict (w : Feedback.Watch) :=
    match chosen.lookup w.slot with
    | some (p,d) => result (.unique (.effect p d))
    | none => result (Feedback.answer facts w)
  IO.println (tagged "Feedback" (Json.mkObj [
    ("members",toJson (ds.map member)),("effect_methods",toJson effects),
    ("sites",toJson (ws.map fun w => [w.caller,w.producer,w.site.name])),
    ("answers",toJson (ws.map verdict)),("valid",toJson (Block.validate final)),
    ("rounds",toJson r.rounds),("heads",toJson (facts.eraseDups.map fun (i,h) => (i,headJson h)))
    ])).compress

def feedbackCases : IO Unit := do
  let w (slot caller producer name : Nat) : Feedback.Watch :=
    ⟨caller,producer,.atom .int,slot,⟨name,none,⟨[],lookup roles⟩,lookup effects⟩⟩
  let sites := [w 10 0 1 4,w 11 0 1 5,w 12 1 0 4,w 13 3 1 5,w 14 3 0 6]
  for hs in [[],[Block.Head.tail 7],[.known 7],[.known 7,.known 8],[.known 8]] do
    for body in [[],[Block.Head.known 7],[.known 8,.tail 8]] do
      for deps in [[],[0],[3,0]] do
        for ann in [none,some [7]] do
          let ds := [Block.Member.mk 0 [] [1] ann,⟨1,hs,deps,none⟩,⟨3,[],[],none⟩,
            ⟨92,body,[1],none⟩,⟨93,[.known 9],[92],none⟩]
          feedback ds sites
          feedback ds.reverse sites.reverse

open Fresh.RoleDemand in
def demands (g : Fresh.Components.Graph) (ds : List Fresh.RoleDemand.Demand) : IO Unit := do
  let d := fun i => ds[i]?.getD {role := 0, inputs := []}
  let xs := expand g d (List.range ds.length)
  let part := (group d xs).labels
  let groups := (xs.map part).eraseDups.map fun c =>
    (c.2,(xs.filter (fun x => part x == c)).map Prod.fst)
  let bounds := fun b : Fresh.RoleDemand.Bounds => Json.mkObj [
    ("center",toJson b.center), ("lower",toJson b.lower), ("upper",toJson b.upper)]
  let items := ds.map fun x => Json.mkObj [
    ("role",toJson x.role), ("inputs",toJson (x.inputs.map bounds)),
    ("outputs",toJson (x.outputs.map fun (k,b) => (k,bounds b)))]
  IO.println (tagged "Demands" (Json.mkObj [
    ("edges",toJson g), ("items",toJson items), ("groups",toJson groups)])).compress

open Fresh.RoleDemand in
def sharedCases : IO Unit := do
  let vars := fun (n : Nat) => (List.range 3).filter (fun k => n.testBit k)
  for i in List.range 64 do
    let ds := (List.range 4).map fun j =>
      Fresh.RoleDemand.Demand.mk (if j == 3 then 1 else 0)
        [{center := 20+j,upper := vars (i+j)},
         {center := 30+j,lower := vars (i/8+j*j)}] [(7,{center := 100})]
    for g in [[],[(1,0)],[(1,2),(2,0),(0,1)]] do
      demands g ds
      demands g ds.reverse
  for i in List.range 8 do
    demands [] ((List.range i).map (series 0))
    demands [] ((List.range i).map fun j => {role := j%2,inputs := []})

def cases : IO Unit := do
  sharedCases
  blocks
  feedbackCases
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
