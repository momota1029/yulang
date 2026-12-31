import Yulang.DemandDecide
import Yulang.DemandDagCost

/-!
Compare source-level compilation, shared register expansions, and the
unrolled symbolic tree. Only construct small unrolled references.
-/
open Yulang Demand RecursiveEffects SignedStructural
open Demand.Interface (Test Output)
open Inference (Comp)

private abbrev M := model 1 Nat
private abbrev C := Comp M
private abbrev T := Ty 1 Nat
private abbrev E := Expr Unit Nat (Fin 1)
private def sig : Unit → Signature M Nat := fun _ => ⟨3, [], .base .int, .base .str⟩
private def int : T := .base .int
private def str : T := .base .str
private def zero : Symbolic.Limits := ⟨0, some 0⟩

private def chain : Nat → E
  | 0 => .var 0
  | n + 1 => .letE (.branch (.lit .bool) (.var 0) (.var 1)) (chain n)

private def joins (n : Nat) : IO Unit := do
  let body := Expr.letE (.var 1) (chain n)
  let some f := Interface.Dag.summarize sig (.lam body) []
    | throw (IO.userError "missing graph")
  let g := f.graph
  let some (q, work) := g.project (g.port.out.test int)
    | throw (IO.userError "unexpanded join")
  unless work == n && q.atomCount ≤ 3 && g.arena.size == n + 1 do
    throw (IO.userError s!"n={n} work={work} atoms={q.atomCount} cells={g.arena.size}")
  let mut old := "skipped"
  if n ≤ 18 then
    let expanded : Output (Fin 2) 1 Nat := Interface.Dag.Cost.tree (n+1)
    old := toString (expanded.test int).atomCount
  if (Interface.summarize sig (.lam body) []).isSome then
    throw (IO.userError "previous leaf restriction did not apply")
  for bad in [false,true] do
    let raw : Directed.Row 1 Nat := [Directed.raw 3]
    let t : C := (.arrow (if bad then str else int) raw (.arrow int [] int raw) [], [])
    unless f.single (some 0) t == some (!bad) do throw (IO.userError "incorrect single use")
    let uses := Plan.joint (.require 0 t) (.require 0 t)
    unless f.check ⟨0,none⟩ uses == some (!bad) do throw (IO.userError "incorrect shared use")
    let compiled := Symbolic.resolve sig .full zero (.lam (.lam body)) t []
    unless compiled.decided == some (!bad) do throw (IO.userError "compiled answer")
  IO.println s!"joins={n} cells={g.arena.size} expandedTreeAtoms={old} visits={work} atoms={q.atomCount}"

-- Both pairs depend on the previous join. Each union offers two
-- different projections of the same pair. Without a fixed assignment
-- neither alternative can export its private assumptions.
private def diamonds (depth : Nat) : Nat → E
  | 0 => .var 0
  | n+1 =>
    let l : E := .pair (.var 0) (.var (depth+2))
    let r : E := .pair (.var 0) (.var (depth+1))
    .letE (.branch (.lit .bool) l r) (diamonds (depth+1) n)

private def target : Nat → T
  | 0 => int
  | n+1 => .union (.pair (target n) .top) (.pair .top int)

-- Same source, now an intersection on the demand side. Both constraints
-- hold on one path, so even symbolic projection can share every join.
private def requirement : Nat → T
  | 0 => int
  | n+1 => .inter (.pair (requirement n) .top) (.pair .top int)

private def choices (n : Nat) : IO Unit := do
  let body := Expr.letE (.var 1) (diamonds 0 n)
  let some f := Interface.Dag.summarize sig (.lam body) []
    | throw (IO.userError "missing join of pairs")
  let g := f.graph
  let t := target n
  let request := g.port.out.test t
  let need := requirement n
  let some (_, polar) := g.project (g.port.out.test need)
    | throw (IO.userError "open negative demand")
  unless polar == 3 * n do throw (IO.userError s!"n={n} polar={polar}")
  let pos : T := .union int int
  let want := fun u => Ty.arrow u [] (.arrow pos [] need []) []
  let ask := fun u => Plan.require 0 ((want u, []) : C)
  unless f.check zero (.joint (ask int) (ask pos)) == some true do
    throw (IO.userError "positive union in domain")
  unless f.check zero (.joint (ask int) (ask str)) == some false do
    throw (IO.userError "one input for both uses")
  let mut openCount := "skipped"
  if n ≤ 10 then
    let some (_, cost) := g.project request | throw (IO.userError "symbolic union")
    unless cost == 3 * (2^n - 1) do throw (IO.userError s!"n={n} symbolic={cost}")
    openCount := toString cost
  for bad in [false, true] do
    let a := if bad then str else int
    let some (ok, cost) := Interface.Dag.evaluate g.arena.lookup g.arena.size
        (fun _ => (a, [])) request | throw (IO.userError "fixed union")
    unless ok == !bad && cost == (if bad then 2 else 3) * n do
      throw (IO.userError s!"n={n} bad={bad} answer={ok} fixed={cost}")
    let c : C := (.arrow a [] (.arrow a [] t []) [], [])
    let some (answered, total) := g.measure (fun _ => (a, [])) (.atom (t, []))
      | throw (IO.userError "fixed value and effects")
    unless answered == ok && total ≤ cost + g.arena.size do throw (IO.userError "full answer")
    unless f.single (some 0) c == some (!bad) do throw (IO.userError "fixed consumer")
    let topChoice : C := (.union (.arrow str [] (.arrow str [] t []) []) c.1, [])
    unless f.single (some 0) topChoice == some (!bad) do throw (IO.userError "outer choice")
    let uses := Plan.joint (.require 0 c) (.require 0 c)
    unless f.check zero uses == some (!bad) do throw (IO.userError "least shared inputs")
    unless (Symbolic.resolve sig .full zero (.lam (.lam body)) c []).decided == some (!bad) do
      throw (IO.userError "compiled union")
    IO.println s!"diamonds={n} cells={g.arena.size} openMeet={polar} openUnion={openCount} fixed={cost} withRows={total} answer={ok}"

-- A copied syntax tree and a chain of explicit binders both use one
-- shared pair at each level. Only the first input grows exponentially.
private def copied : Nat → E
  | 0 => .var 0
  | n+1 => let t := copied n; .pair t t

private def nested : Nat → E
  | 0 => .var 0
  | n+1 => .letE (.pair (.var 0) (.var 0)) (nested n)

private def pairs (n : Nat) (copy : Bool) : IO Unit := do
  let e := if copy then copied n else nested n
  let some f := Interface.Dag.summarize sig e [] | throw (IO.userError "missing pair graph")
  let g := f.graph
  unless g.arena.size == n do throw (IO.userError s!"n={n} cells={g.arena.size}")
  for bad in [false, true] do
    let t := (List.range n).foldl (fun a _ => Ty.pair a .top) (if bad then str else int)
    let some (q, work) := g.project (g.port.out.test t) | throw (IO.userError "pair target")
    unless work == n && q.atomCount == 1 do throw (IO.userError s!"n={n} work={work}")
    unless f.single (some 0) (.arrow int [] t [], []) == some (!bad) do
      throw (IO.userError "pair consumer")
  IO.println s!"pairs={n} copied={copy} cells={g.arena.size}"

def main : IO Unit := do
  for n in [1, 2, 3, 8, 12, 18, 64, 256, 1024] do joins n
  for n in [1, 2, 4, 8, 10, 12] do pairs n true
  for n in [1, 8, 64, 256, 1024] do pairs n false
  for n in [1, 2, 4, 8, 10, 32, 64, 128, 256] do choices n
