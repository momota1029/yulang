import Yulang.OpenSolver
import Yulang.OpenLower

/-!
Deterministic size checks and adversarial cases. The Cartesian reference
runs only through width 64. No timings are inferred from these counts.
-/

open Yulang Inference OpenGraph SignedStructural
open TypeConstraintGraph (Problem splitInequality solveOpen completeFragment)

private abbrev R := Directed.Row 1 Nat
private abbrev G := Ty 1 Nat
private abbrev T (n : Nat) := TyTerm (Fin n)

private def emptyRows {n : Nat} : Fin n → R := fun _ => []

private def require (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw <| IO.userError msg

private def combine {n : Nat} (f : T n → T n → T n) : List (T n) → T n
  | [] => .bottom
  | head :: tail => tail.foldl f head

private def widthTest (n : Nat) : IO Unit := do
  let j := Flow.rectangle n n
  let x := combine .union j.left
  let y := combine .inter j.right
  let p := [(x, y)]
  let s := pack p
  let graph := edges emptyRows s.bounds
  let visits := totalWork p
  require (s.bounds.length == 1 && s.guards.isEmpty && s.rows.isEmpty) "split rectangle"
  require (visits == 4 * n - 2 && visits == inputSize p) "exposed type nodes"
  require (graph.length == 2 * n && graph.all (fun c => match c with
    | .flow .. => true
    | _ => false)) "missing star edges"
  if n ≤ 64 then
    let some old := splitInequality x y | throw <| IO.userError "missing Cartesian split"
    require (old.length == n * n) "wrong reference size"
  -- A lower on the first source must reach the last demand through the star.
  let some a := j.left.head? | throw <| IO.userError "missing producer"
  let some b := j.right.getLast? | throw <| IO.userError "missing demand"
  let test (u : T (n + n)) := solveOpen emptyRows [(x, y), (.base .int, a), (b, u)]
  let .solved _ := test (.base .int) | throw <| IO.userError "lost witness"
  let .unsat := test (.base .str) | throw <| IO.userError "lost conflict"
  IO.println s!"width={n} visits={visits} flows={graph.length} pairs={n*n}"

private def chainTest (n : Nat) : IO Unit := do
  let first : T (n + 1) := .var ⟨0, by omega⟩
  let last : T (n + 1) := .var (Fin.last n)
  let chain : Problem (n + 1) := (List.finRange n).map fun i =>
    (.var i.castSucc, .var i.succ)
  let p := (.base .int, first) :: chain ++ List.replicate n (last, .base .int)
  let graph := edges emptyRows (pack p).bounds
  let uppers := graph.filterMap fun
    | .upper i _ => some i.val
    | _ => none
  require (graph.length == 2 * n + 1 && uppers == List.replicate n n)
    "singleton jobs must share the original endpoint"
  let .solved v := solveOpen emptyRows p | throw <| IO.userError "chain"
  require (StructuralDecisions.equivalentSigned (v (Fin.last n)) (.base .int)) "chain exit"
  let .unsat := solveOpen emptyRows ((last, .base .str) :: p)
    | throw <| IO.userError "chain conflict"
  let independent : Problem n := (List.finRange n).flatMap fun i =>
    [(.base .int, .var i), (.var i, .base .int)]
  let .solved _ := solveOpen emptyRows independent | throw <| IO.userError "independent"
  IO.println s!"chain={n} upperUses={uppers.length} upperSources=1 independent={n}"

private def cycles : IO Unit := do
  let ps : List (ValueBounds.Problem 5 R) :=
    [[.flow 1 0, .flow 0 1, .flow 2 2],
     [.lower (.base .int) 2, .lower (.base .str) 0, .lower (.base .int) 2,
      .flow 0 1, .flow 1 0, .flow 1 2, .flow 2 3, .flow 2 3,
      .upper 3 (.union (.base .int) (.base .str)), .upper 3 .top],
     [.lower (.base .str) 2, .flow 2 1, .flow 1 2, .upper 1 (.base .int)],
     [.check (.base .int) (.base .str)]]
  for p in ps do
    let fast := ValueBoundSolvers.solveSigned p
    let slow := ValueBounds.solve StructuralDecisions.checkSigned p
    require (fast.isSome == slow.isSome) "reference solver disagreement"
    let v := ValueBounds.Reverse.prepare p
    for i in List.finRange 5 do
      require (StructuralDecisions.equivalentSigned (v i) (ValueBounds.least p i))
        "reachability disagreement"
  let some v := ValueBoundSolvers.solveSigned ps[1]! | throw <| IO.userError "cycle exit"
  let .union (.base .int) (.union (.base .str) (.union (.base .int) .bottom)) := v 3
    | throw <| IO.userError "changed seed order or duplicates"
  let .bottom := v 4 | throw <| IO.userError "unrelated component"

private def openCases : IO Unit := do
  let i : T 3 := .base .int
  let s : T 3 := .base .str
  let x : T 3 := .var 0
  let y : T 3 := .var 1
  let z : T 3 := .var 2
  let p : Problem 3 := [(.pair (.union x i) (.variant 3 y),
    .pair (.inter y z) (.variant 3 z)), (z, x), (x, i)]
  require (completeFragment p && (TypeConstraintGraph.splitProblem p).isNone)
    "unions beneath constructors"
  let .solved v := solveOpen emptyRows p | throw <| IO.userError "product cycle"
  require ((List.finRange 3).all fun a => StructuralDecisions.equivalentSigned (v a) (.base .int))
    "broken variable sharing in product"
  let .unsat := solveOpen emptyRows ((y, s) :: p) | throw <| IO.userError "broken cycle"
  let r : Fin 3 → R := fun a => if a == 0 then [⟨1, fun _ => -1⟩] else []
  let good : Problem 3 :=
    [(.arrow (.inter x y) (.var 0) (.union z x) .empty,
      .arrow (.union i z) .empty (.inter y i) (.var 0))]
  let .solved w := solveOpen r good | throw <| IO.userError "arrow reversal"
  require (StructuralDecisions.equivalentSigned (w 0) (.base .int)) "argument did not reverse"
  let bad : Problem 3 := [(.arrow i .empty y (.var 0), .arrow x .empty i .empty)]
  let .unsat := solveOpen r bad | throw <| IO.userError "lost negative output row"
  let .solved _ := solveOpen emptyRows bad | throw <| IO.userError "fixed rows not respected"
  -- Even the approximation satisfies this demand. The exact first field fails.
  let guard : Problem 3 := [(i, x), (.pair x s, .union (.pair s s) s)]
  require (completeFragment guard) "passive guard outside complete fragment"
  let .unsat := solveOpen emptyRows guard | throw <| IO.userError "passive mismatch"
  let nested : Problem 3 := [(.pair x i, y)]
  let .solved _ := solveOpen emptyRows nested | throw <| IO.userError "missing product lower"
  let partialCase := (i, x) :: nested
  let .residual _ := solveOpen emptyRows partialCase | throw <| IO.userError "expected residual"
  let .unsat := solveOpen emptyRows (partialCase ++ guard)
    | throw <| IO.userError "a residual hid a later passive rejection"
  let witness : Fin 3 → G := fun a =>
    if a == 0 then .base .int else .pair (.base .int) (.base .int)
  require ((OpenGraph.compile partialCase).check emptyRows witness) "a larger assignment works"

def main : IO Unit := do
  cycles
  openCases
  for n in [2, 8, 64, 256, 1024] do widthTest n
  chainTest 1024
