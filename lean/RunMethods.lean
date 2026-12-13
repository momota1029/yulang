import Fresh.EffectMethodScc
import Fresh.UnionProgramBridge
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

def demandJSON (x : Fresh.RoleDemand.Demand) : Json :=
  let bounds := fun b : Fresh.RoleDemand.Bounds => Json.mkObj [
    ("center",toJson b.center), ("lower",toJson b.lower), ("upper",toJson b.upper),
    ("lower_terms",toJson b.lowerTerms), ("upper_terms",toJson b.upperTerms)]
  Json.mkObj [("role",toJson x.role), ("inputs",toJson (x.inputs.map bounds)),
    ("outputs",toJson (x.outputs.map fun (k,b) => (k,bounds b)))]

namespace ProgramCases
open Fresh.Interval.UnionFlow

/-- The operands at slots 2 and 8 are forced by the conditional and
    addition. Neither marker is a user annotation on a parameter. -/
def source (cycle : Bool) (g : Fresh.Components.Graph) (ds : List Fresh.RoleDemand.Demand) : Returns.Program 0 where
  names := [0,1]
  catalog _ := ⟨0,#[]⟩
  steps _ := []
  fuel := 0
  roles := {needs := g}
  occurrences := some ⟨fun i => (List.range (ds.length/2)).map fun j => 2*j+i,
    fun i => ds[i]?.getD ⟨0,[],[]⟩⟩
  decl
    | 0 => ⟨0,.value (.bind (.scalar (.lit 2 (.bit true)))
        (.branch 1 (.read 2) (.read 0) (.jump 3 1 (.read 0))))⟩
    | _ => ⟨4,.value (.bind (.scalar (.lit 8 (.num 1)))
        (.branch 5 (.lit 6 (.bit true)) (.scalar (.binary 7 .add (.read 8) (.lit 9 (.num 0))))
          (if cycle then .jump 10 0 (.read 4) else .scalar (.lit 10 (.num 0)))))⟩

def reportAll (cycle : Bool) (g : Fresh.Components.Graph) (ds : List Fresh.RoleDemand.Demand) : IO Unit := do
  let p := source cycle g ds
  let entries := p.compile.map fun file =>
    let table := Returns.load file
    [0,1].flatMap fun i => [Base.int,.bool,.str,.rat,.float].map fun k =>
      (table.read (Specialize.key i k)).map fun e =>
        let out := (e.outputs.headD (0,[])).2
        [Base.int,.bool,.str,.rat,.float].map fun v => out.contains v
  IO.println (tagged "Program" (Json.mkObj [
    ("cycle",toJson cycle),("edges",toJson g),("items",toJson (ds.map demandJSON)),
    ("entries",toJson entries)])).compress

def report (cycle : Bool) (g : Fresh.Components.Graph) (a b : Fresh.RoleDemand.Demand) : IO Unit :=
  reportAll cycle g [a,b]

def run : IO Unit := do
  for cycle in [false,true] do
    for n in [1,2,3,4] do
      for seed in [true,false] do
        for end₀ in [0,2] do
          let chain := (List.range n).map fun k => [0,1].map fun side =>
            let x := if k == 0 && seed then 11 else 12+2*k+side
            let y := if k+1 == n then (if side == 0 then end₀ else 8) else 14+2*k+side
            Fresh.RoleDemand.Demand.mk k [{center := x}] [(0,{center := y})]
          reportAll cycle [] chain.flatten
          reportAll cycle [] chain.reverse.flatten
    for (r,g) in [(0,[]),(1,[]),(1,[(1,0)]),(1,[(1,2),(2,0),(0,1)])] do
      for i in List.range 32 do
        let x := if i.testBit 0 then 2 else 0
        let y := if i.testBit 1 then 5 else 8
        let k := if i.testBit 2 then 0 else 1
        let v := if i.testBit 3 then 13 else 14
        let m := if i.testBit 4 then 15 else 16
        report cycle g ⟨0,[{center := 11,upper := [13]},{center := 17,lower := [15]}],
          [(0,{center := x})]⟩
          ⟨r,[{center := 12,upper := [v]},{center := 18,lower := [m]}],[(k,{center := y})]⟩
        report cycle g ⟨0,[{center := x,upper := [13],lowerTerms := [0]}],
          [(0,{center := 2})]⟩
          ⟨r,[{center := y,upper := [v],upperTerms := [8]}],[(k,{center := 8})]⟩

end ProgramCases

open Fresh.RoleDemand in
def demands (g : Fresh.Components.Graph) (ds : List Fresh.RoleDemand.Demand) : IO Unit := do
  let d := fun i => ds[i]?.getD {role := 0, inputs := []}
  let xs := expand g d (List.range ds.length)
  let part := (group d xs).labels
  let groups := (xs.map part).eraseDups.map fun c =>
    (c.2,(xs.filter (fun x => part x == c)).map Prod.fst)
  let items := ds.map demandJSON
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
  -- Variable equality may transfer across roles and across positions.
  -- Include cycles without a first step, and seeds solely in upper bounds.
  for i in List.range 32 do
    let ds := (List.range 6).map fun j =>
      let k := j/2
      let side := j%2
      let init := if k == 0 && i.testBit 0 then 20 else 30+2*k+side
      let z := 30+2*((k+1)%3)+side
      let extra := if i.testBit 1 then 0 else side
      let name := if k == 1 && i.testBit 2 then side else 0
      let inp := if i.testBit 3 then [{center := 50+j,upper := [init]}] else [{center := init}]
      let args := if i.testBit 4 then inp ++ [{center := 90+extra}] else inp
      Fresh.RoleDemand.Demand.mk k args [(name,{center := z})]
    demands [] ds
    demands [] ds.reverse
  for i in List.range 8 do
    demands [] ((List.range i).map (series 0))
    demands [] ((List.range i).map fun j => {role := j%2,inputs := []})

def cases : IO Unit := do
  sharedCases
  ProgramCases.run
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
