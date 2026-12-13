import Fresh.FlowProgram

/-! Exercise the executable counter and the 63/64/65 boundaries.
    The first few overlapping walks force the adaptive switch. Several
    components use the same bit in successive words. -/
open Fresh Fresh.Interval.UnionFlow

def main : IO Unit := do
  let g : Components.Graph :=
    [(0,1),(1,0),(1,2),(3,2),(3,3),(64,65),(65,64),(65,66),(129,65),(130,1)]
  -- Five of the ten edges are internal. Repeated external edges still count.
  unless FlowBatch.crossing g == 5 && FlowBatch.crossing ((1,2)::g) == 6 do
    throw (IO.userError "incorrect boundary edge count")
  let cycle := FlowBatch.packed [(0,1),(1,0),(2,2)] (List.range 140)
  unless cycle.cost == 0 && cycle.test 1 0 && !cycle.test 2 0 do
    throw (IO.userError "internal edges should require no transfers")
  for n in [0,1,63,64,65,127,128,129,140] do
    let xs := (List.range n).reverse
    let queries := [0,1,2,3,64,65,66,129,130,141]
    let lots := FlowBatch.packed g xs
    unless lots.cost == FlowBatch.passes n * 5 do
      throw (IO.userError "wrong number of transfers")
    let inputs := [0,0,0,0] ++ xs
    let fast := FlowBatch.copies g inputs
    unless lots.setup == fast.setup && lots.setup ≤ 7 * g.length &&
        (lots.setup == 0) == (n == 0) do
      throw (IO.userError "incorrect DFS count for the adaptive switch")
    unless fast.cost ≤ inputs.length + FlowBatch.rounds inputs.length * g.length do
      throw (IO.userError "work bound exceeded")
    for i in [:142] do
      let targets := reach g [i]
      for j in i::queries do
        unless lots.test i j == (xs.contains i && targets.contains j) &&
               fast.test i j == (inputs.contains i && targets.contains j) do
          throw (IO.userError s!"incorrect projection for {i} → {j} with {n} inputs")
    IO.println s!"{n} inputs, {lots.cost} packed edge transfers, {lots.setup} DFS pops"
