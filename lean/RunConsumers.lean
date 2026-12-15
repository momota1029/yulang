import Fresh.UnionConsumerProgram
import Fresh.UnionOpenSpine
import Lean.Data.Json

/-! Differential inputs for the source-facing Rust adapters. -/
namespace Fresh.Interval.UnionFlow.Compare
open Lean (Json toJson)
open Returns Returns.Consumer

def bits (x : Bits) := #[x.int,x.str,x.bool,x.rat,x.float]
def choices : List Bits :=
  let bs := [false,true]
  bs.flatMap fun i => bs.flatMap fun s => bs.flatMap fun b =>
    bs.flatMap fun r => bs.map fun f => ⟨i,s,b,r,f⟩

def value : UnionFlow.Value → Json
  | .num n => Json.mkObj [("Num",toJson (toString n))]
  | .rat q => Json.mkObj [("Rat",toJson [toString q.num,toString q.den])]
  | .float v => Json.mkObj [("Float",toJson (Yulang.Binary64.toWord v).val)]
  | .bit b => Json.mkObj [("Bit",toJson b)]
  | .text s => Json.mkObj [("Text",toJson s)]

def resultJson : Returns.Result → Json
  | .ok (.scalar v) => value v
  | .ok (.tagged o tag v) =>
    .arr #[toJson o,toJson tag,if o == 0 && tag == 0 then .null else value v]
  | .abort s => Json.mkObj [("Abort",toJson s)]
  | .timeout => .str "Timeout"
  | .stuck => .str "Stuck"

def layout : Returns.Catalog
  | 0 => ⟨1,#[0,1]⟩
  | 1 => ⟨2,#[1,2]⟩
  | _ => ⟨1,#[1,1]⟩

def test (source : String) (d : Definition) (fs : List Heads.Function) : IO Unit := do
  let m : Heads.Source := ⟨List.range fs.length,fun i =>
    fs[i]?.getD ⟨0,.read 0⟩,layout,{}⟩
  let compiled := d.compile m
  let mut rows := #[]
  if let some l := compiled then
    let lib := l.link
    let masks := if l.layout.arity == 1 then choices.map fun a => #[a]
      else choices.flatMap fun a => choices.map fun b => #[a,b]
    for xs in #[] :: #[blank,blank,blank] :: masks do
      let mut out := Json.null
      let mut samples := #[]
      if let some u := lib.bind xs then
        let o := match u.kind with | .named owner => toJson owner | .scalar => Json.null
        out := .arr #[o,toJson ((ports layout u.kind).map fun j => bits (mask u.outputs j))]
        for tag in [0,1,2] do
          for v in [none,some (.num 3),some (.text "x"),some (.bit true),
              some (.rat (Rat.ofInt 2)),some (.float (Number.toFloat (Rat.ofInt 2)))] do
            for n in [0,1,4] do
              let r := u.run n ⟨d.owner,tag,v⟩
              if r == some .stuck then throw (IO.userError source)
              let arg := toJson (v.map value)
              samples := samples.push (Json.arr #[toJson tag,arg,toJson n,toJson (r.map resultJson)])
      rows := rows.push (Json.mkObj [("inputs",toJson (xs.map bits)),("out",out),("samples",.arr samples)])
  -- Names for the three owner slots of this fixture's catalog. Host
  -- declarations can carry different numeric IDs after loading the prelude.
  IO.println (Json.mkObj [("source",toJson source),("owner",toJson d.owner),
    ("owners",toJson ["opt","result","both"]),
    ("cells",toJson (compiled.map fun l => l.plan.cells.length)),("rows",.arr rows)]).compress

def programs : IO Unit := do
  let zero : Heads.Function := ⟨0,.scalar (.lit 1 (.num 0))⟩
  let id : Heads.Function := ⟨2,.read 2⟩
  let ok : Heads.Function := ⟨3,.make 4 1 0 (some (.read 3))⟩
  let err : Heads.Function := ⟨7,.make 8 1 1 (some (.read 7))⟩
  let inc : Heads.Function := ⟨11,.scalar (.binary 12 .add (.read 11) (.lit 13 (.num 1)))⟩
  let opt : Definition := ⟨0,#[0,1],[]⟩
  test "my get v = case v: nil -> 0, just x -> x\nget" opt [zero,id]
  test "my f v = case v: nil -> 0, just x -> x + 1\nf" opt [zero,inc]
  test "my f v = case v: nil -> 0, just x -> x, just n -> n + 1\nf"
    {opt with extra := [(1,2)]} [zero,id,inc]
  test "my swap v = case v: ok x -> err x, err x -> ok x\nswap"
    ⟨1,#[0,1],[]⟩ [err,ok]
  test "my wrap v = case v: nil -> builtin::abort \"missing\", just x -> ok x\nwrap"
    opt [⟨0,.abort 1 (.lit 2 (.text "missing"))⟩,ok]
  test "my wrap v = case v: nil -> spin 0, just x -> ok x\nmy spin x = spin x\nwrap"
    opt [⟨0,.jump 1 2 (.lit 2 (.num 0))⟩,ok,⟨7,.jump 8 2 (.read 7)⟩]
  test "enum both 'a = left 'a | right 'a\nmy f v = case v: both::left x -> x, both::right n -> n + 1\nf"
    ⟨2,#[0,1],[]⟩ [id,inc]
  test "my f v = case v: nil -> 0, just x -> ok x\nf" opt [zero,ok]
  test "my f v = case v: nil -> 0\nf" ⟨0,#[0],[]⟩ [zero]

open OpenFlow.Builder

def lists : IO Unit := do
  let forms : List (String × List (Element String)) :=
    [("[]",[]),("[1]",[.fixed 0 "int"]),("[1, x]",[.fixed 0 "int",.input 1]),
     ("[x, x, 1.25]",[.input 0,.input 1,.fixed 2 "float"]),
     ("[true, \"s\", x]",[.fixed 0 "bool",.fixed 1 "str",.input 2])]
  for (body,es) in forms do
    let q := summarize es
    for xs in [[],["int"],["float"],["frac"],["new::T","str"]] do
      let w := OpenFlow.Builder.bind es xs 7
      IO.println (Json.mkObj [("source",toJson ("my f x = " ++ body)),
        ("argument",toJson xs),("lower",toJson w.lo.eraseDups),("center",toJson w.center),
        ("copies",toJson q.copies),("fixed",toJson q.fixed.eraseDups)]).compress

end Fresh.Interval.UnionFlow.Compare

def main : IO Unit := do
  Fresh.Interval.UnionFlow.Compare.programs
  Fresh.Interval.UnionFlow.Compare.lists
