import Fresh.WeakProgram
import Lean.Data.Json

/-! Generate concrete sources alongside resolved programs. Compare the
    acceptance decision, all plan operands, the result slot and execution. -/
namespace Fresh.Weak.Compare
open Lean (Json toJson)
open Yulang.LiteralCasts
open Fresh.Interval.UnionFlow.OpenFlow.Boundary (Ground)

def int : Ground := .base .int
def text : Ground := .base .str
def bit : Ground := .base .bool
def uid : Ground := .nominal 70 []
def fail : Ground := .nominal 71 []
def registry : Yulang.CastGraph.Registry 3 :=
  ⟨fun i => if i = 0 then int else if i = 1 then uid else fail,[(0,1),(0,2)]⟩

def label (t : Ground) : String :=
  if t == int then "int" else if t == text then "str" else if t == bit then "bool"
  else if t == uid then "user_id" else "reject"

def vm : Machine String where
  load _ e := if e.source == bit then "true" else if e.source == text then "s"
    else if e.site == 1 then "1" else "2"
  convert a t x := if a == t then .ok x else if t == fail then .error ("bad " ++ x)
    else .ok ("id " ++ x)

def item (site : Nat) (op : Instruction) := Json.arr #[
  toJson (label op.original.source),toJson (vm.load site op.original),
  toJson (match op with | .keep _ => false | .boundary e t => e.source != t)]

def plan (p : Plan) :=
  let ty := match p.elementType with
    | .expected t => toJson (label t)
    | .unionOf ts => toJson ((ts.map label).eraseDups.mergeSort)
  Json.arr #[ty,toJson (p.instructions.map (item p.construction))]

def result (p : Program) : IO Json := do
  let some image := p.infer Yulang.Casts.equalityCompatibility registry | return .null
  let v ← match vm.drive image with
    | .ok (some xs) => pure (toJson xs)
    | .error msg => pure (toJson msg)
    | .ok none => throw (IO.userError "invalid result slot")
  return .arr #[toJson image.result,toJson (image.code.map plan),v]

def test (s : String) (ds : List Decl) (r : Nat) : IO Unit := do
  let out ← result ⟨ds,r⟩
  IO.println (Json.mkObj [("source",toJson s),("out",out)]).compress

def starts : List (String × Expr) := [
  ("my e = []",.literal 0 []),
  ("my e = [1]",.literal 0 [(1,int)]),
  ("my e = [1, 2]",.literal 0 [(1,int),(2,int)]),
  ("my empty x = []\nmy e = empty 2",.call (emptyAt 0)),
  ("my f x = [1, x, x]\nmy e = f 2",.call ⟨0,[.fixed 1 int,.input 2,.input 3],int⟩),
  ("my f x = [1, x]\nmy e = f true",.call ⟨0,[.fixed 1 int,.input 2],bit⟩),
  ("my f x = [x]\nmy e = f \"s\"",.call ⟨0,[.input 2],text⟩)]

def ann : Option Ground → String
  | none => ""
  | some t => ": list " ++ label t

def examples : IO Unit := do
  let ts := [none,some int,some text,some bit,some uid,some fail]
  for (s,expr) in starts do
    for x in ts do
      for y in ts do
        for (rhs,id) in [("e",0),("a",1)] do
          let src := s ++ "\nmy a" ++ ann x ++ " = e\nmy b" ++ ann y ++ " = " ++ rhs
          let ds : List Decl := [⟨0,.build expr,none⟩,⟨1,.alias 0,x⟩,⟨2,.alias id,y⟩]
          test (src ++ "\ne") ds 0
          test (src ++ "\nb") ds 2
  let first : Decl := ⟨0,.build (.call ⟨0,[.fixed 1 int,.input 2],text⟩),none⟩
  for t in ts do
    test ("my f x = [1, x]\nmy a = f \"s\"\nmy b" ++ ann t ++ " = f 2\na")
      [first,⟨1,.build (.call ⟨1,[.fixed 1 int,.input 2],int⟩),t⟩] 0
  test "my a = x\na" [⟨0,.alias 1,none⟩] 0

end Fresh.Weak.Compare

def main := Fresh.Weak.Compare.examples
