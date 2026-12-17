import Yulang.WeightedLayout
import Lean.Data.Json

/-! Small independently measured Japanese paragraphs with one piece per
ideograph. Compare to the packed Rust solver, including infeasible pages. -/
open Yulang.JointLayout Yulang.WeightedLayout
open Lean (toJson)

private def sample (width height : Nat) (sizes : List Nat) (heads : List Bool) (p : Policy) :
    String × String := Id.run do
  let text := sizes.map fun n => String.ofList (List.replicate n '字')
  let params := [p.line,p.tail,p.page,p.gap,p.space.low,p.space.normal,p.space.high]
  let input := (toJson [toJson width,toJson height,toJson text,toJson heads,toJson params]).compress
  let paper := Paper.ofParagraphs width height (sizes.map fun n => List.replicate n {body:=2})
  let flags := (sizes.zip heads).flatMap fun (n,h) => List.replicate n h
  let sheet : Sheet := ⟨paper,1000*height,0,p,flags,[],[]⟩
  let some xs := sheet.solve | return (input,"no pages")
  let mut ends := #[]
  let mut pages := #[]
  let mut rows := 0
  let mut start := 0
  for x in xs do
    let i := paper.parts.length - x.remaining
    ends := ends.push (3*(i-start))
    if paper.parts[i-1]?.any (·.last) then start := i
    rows := rows+1
    if x.page then
      pages := pages.push rows
      rows := 0
  return (input,s!"{ends.toList}/{pages.toList}")

def main (args : List String) : IO Unit := do
  let [binary] := args | throw (IO.userError "expected typeset binary")
  let mut cases := #[]
  for h in [2,3,4] do
    for w in [4,6] do
      for p in [Policy.mk 40 1 16 1 1 10 ⟨0,0,0⟩,
                Policy.mk 40 2 8 1 3 5 ⟨1,3,6⟩,
                Policy.mk 40 0 0 0 0 0 ⟨0,0,2⟩] do
        for sizes in [[1,1,1],[1,3,1],[4,6,4],[1,1,2,1],[3,2,4],[6],[2,5],[2,1,3,2]] do
          for mask in [0,1,2,3,4] do
            let heads := (List.range sizes.length).map (fun i => mask.testBit i)
            cases := cases.push (sample w h sizes heads p)
  let output ← IO.Process.run {cmd:=binary,args:=#["--check-weighted"]}
    (String.intercalate "\n" (cases.toList.map Prod.fst) ++ "\n")
  let answers := output.trimAsciiEnd.toString.splitOn "\n"
  unless answers.length == cases.size do throw (IO.userError "wrong number of results")
  for (input,want) in cases, actual in answers do
    unless want == actual do throw (IO.userError s!"{input} Lean={want}, Rust={actual}")
  IO.println s!"Lean and Rust agree on {cases.size} weighted layouts."
