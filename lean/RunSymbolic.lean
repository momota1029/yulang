import Yulang.DemandSeparationCost

/-!
Compare the prior executable plan with symbolic compilation. Time and
memory are deliberately outside these counters. Older plans are forced
only for small inputs. A large failing example cannot silently fall back
to the old plan because the direct decision is checked first.
-/
open Yulang
open Demand Demand.SymbolicScale RecursiveEffects

private def ordinary (n : Nat) : IO Unit := do
  let t := target first last n
  let p := compile sig .full idFn [] (t, [])
  let (result, count) := p.survey
  unless result.decided == some false && count == 2^(n+1) do
    throw (IO.userError s!"unexpected prior plan at {n}, visits {count}")
  IO.println s!"prior choices={n+1} terminals={count}"

private def atUses (n : Nat) : IO Unit := do
  let use : E := .variant 0 (.var 0)
  let tag := fun a b : T => SignedStructural.Ty.union (.variant 0 a) (.variant 0 b)
  let start := tag (arrow int int) (arrow str str)
  let endBad := tag (arrow (other 1) (other 1)) (arrow (other 2) (other 2))
  let sites := List.range n
  let body := sites.foldr (fun _ r => Expr.pair use r) use
  let goal := fun t => sites.foldr (fun _ r => SignedStructural.Ty.pair start r) t
  let limit : Symbolic.Limits := ⟨n+1, some 0⟩
  for (t, expected) in [(goal endBad, false), (goal start, true)] do
    let uses := compile sig .full body [none] (t, [])
    unless Symbolic.tryShared sig .full limit idFn [] uses == some expected do
      throw (IO.userError s!"unexpected direct decision at {n+1} sites")
    let e := Expr.app (.lam body) idFn
    unless (Symbolic.automatic sig .full limit e (t, [])).decided == some expected do
      throw (IO.userError s!"application disagreed at {n+1} sites")
  IO.println s!"shared sites={n+1} success=true conflict=false"

private def fast (n : Nat) : IO Unit := do
  let t := target first last n
  let some (q, 0) := check t | throw (IO.userError "no projection")
  let (answer, visits) := Symbolic.survey q
  unless q.nodeCount == 8*n+7 && answer == some false && visits ≤ 16*(n+1) &&
      (Symbolic.automatic sig .full ⟨0, some 0⟩ idFn (t, [])).decided == some false do
    throw (IO.userError s!"probe disagreed at {n+1} choices")
  IO.println s!"symbolic choices={n+1} nodes={q.nodeCount} atomsVisited={visits} table=0"

private def matrix (n : Nat) : IO Unit := do
  let u := SignedStructural.Ty.union int str
  let late := SignedStructural.Ty.union (arrow (other 1) (.union (other 1) int))
    (arrow (other 2) (.union (other 2) str))
  let early := SignedStructural.Ty.union (arrow int u) (arrow int (.union u (other 1)))
  let joint := SignedStructural.Ty.union (arrow str u) (arrow str (.union u (other 2)))
  for (t, expected) in [(target first late n, false), (target early joint n, true)] do
    let some (q, _) := check t | throw (IO.userError "no projection")
    let .ok batch := q.batches {} | throw (IO.userError "not one batch")
    let cells := Binary.survey (Batch.agree (.isolated Unit)) batch.clauses
    unless (Symbolic.probe q).isNone && (Symbolic.decide (some n) q).isNone &&
        cells.answer == expected && cells.inputCells == 4*(n+1)^2 &&
        (Symbolic.decide (some (n+1)) q) == some expected &&
        (Symbolic.resolve sig .full ⟨0, some (n+1)⟩ idFn (t, []) []).decided == some expected do
      throw (IO.userError s!"table mismatch at {n+1} choices with answer {expected}")
    IO.println s!"pairs={n+1} result={expected} inputs={cells.inputCells} cells={cells.tableCells}"

-- Exhaust all ordered quadruples of eight arrows, including duplicates.
-- The input and latent rows can disagree even at the same value type.
private def compareAll : IO Unit := do
  let raw : Directed.Row 0 Nat := [Directed.raw 7]
  let u := SignedStructural.Ty.union int str
  let variants : List T := [arrow int int, arrow str str, arrow int str, arrow str int,
    arrow int u, arrow str u, .arrow int raw int [], .arrow int [] int raw]
  let mut accepted := 0
  let mut rejected := 0
  let mut probe := 0
  for a in variants do
    for b in variants do
      for c in variants do
        for d in variants do
          let t := SignedStructural.Ty.inter (.union a b) (.union c d)
          let some (q, _) := check t | throw (IO.userError "missing constraints")
          let old := (resolve sig .full idFn (t, []) []).decided
          let symbolic := Symbolic.decide (some 2) q
          unless old.isSome && old == symbolic && old == some (q.solve (.isolated Unit)) do
            throw (IO.userError s!"disagreement at {accepted + rejected}")
          if old == some true then accepted := accepted + 1 else rejected := rejected + 1
          if (Symbolic.probe q).isSome then probe := probe + 1
  IO.println s!"compared={accepted+rejected} accepted={accepted} rejected={rejected} probe={probe}"

def main : IO Unit := do
  for n in [1, 3, 5, 7] do
    ordinary n
    fast n
  for n in [15, 63, 255, 1023] do
    fast n
    atUses n
  for n in [7, 31, 79] do
    matrix n
  compareAll
