import Yulang.DemandComponentExamples
import Yulang.DemandSpineSize
import Yulang.DemandBoolean

/-!
Differential checks and deterministic work counters for the public
checker, the standalone component solver, and the finite-flow bridge.
No wall-clock thresholds. The unsplit exponential cases are deliberately
restricted to small instances.
-/
open Yulang
open Demand RecursiveEffects SignedStructural
open Inference (Comp)

private abbrev M := model 0 Nat
private abbrev T := Ty 0 Nat
private abbrev E := Expr Empty Nat (Fin 0)
private abbrev C := Comp M
private def sig : Empty → Signature M Nat := Empty.elim
private def int : T := .base .int
private def str : T := .base .str

private def separated (n : Nat) : IO Unit := do
  let p := ComponentScale.problem (n-1)
  let (result, visits) := Components.survey Components.single_routes p
  unless !result && visits == n+1 && Spine.decide (some 0) p == some false do
    throw (IO.userError s!"incorrect separated decision at {n}")
  let mut old := "skipped"
  if n ≤ 8 then
    let (ok, v) := p.solveCounted (.isolated _)
    unless !ok && v == 2^n do throw (IO.userError s!"unsplit count at {n}")
    old := toString v
  IO.println s!"ternary n={n} joint={old} separated={visits} possiblePairs={9*n}"

-- The body returns every input. Each use constrains only one slot.
-- Neutral bounds are explicit in the original source of the demand.
private def body (n : Nat) : E :=
  (List.range n).foldr (fun i p => .pair (.var i) p) (.lit .int)

private def use (n i tag : Nat) (conflict : Bool) : T :=
  let xs := List.range n
  let out := if conflict then (tag + 1) % 3 else tag
  let result := xs.foldr (fun j t =>
    Ty.pair (if i == j then .variant out .top else .top) t) int
  xs.foldl (fun t j => .arrow (if i == j then .variant tag int else .bottom) [] t []) result

private def demand (n : Nat) (bad : Bool) : T :=
  let clause := fun i =>
    let alt := fun t => use n i t (bad && i+1 == n)
    Ty.union (alt 0) (.union (alt 1) (alt 2))
  (List.range (n-1)).foldr (fun i rest => .inter (clause i) rest) (clause (n-1))

private def curried (n : Nat) : IO Unit := do
  let e := Spine.lams n (body n)
  for bad in [false, true] do
    let goal : C := (demand n bad, [])
    let some (p, 0) := Spine.constraints sig .full [] n (body n) (.require 0 goal) 0
      | throw (IO.userError "missing curried projection")
    let compact := Fixed.discharge p.trim
    let bins := Components.parts Components.single compact
    let limit : Symbolic.Limits := ⟨0, some 0⟩
    let hit := (Spine.method sig .full limit).tryShared e [] (.require 0 goal)
    let compiled := Symbolic.resolve sig .full limit e goal []
    unless hit == some (!bad) && compiled.decided == hit && p.atomCount == 6*n*n &&
        compact.atomCount == 6*n && bins.length == n do
      throw (IO.userError s!"curried n={n}, bad={bad}, atoms={p.atomCount}, remaining={compact.atomCount}, groups={bins.length}")
    if n ≤ 4 then
      unless (resolve sig .full e goal []).decided == hit do
        throw (IO.userError "curried reference mismatch")
    if bad then
      IO.println s!"curried n={n} targetNodes={StructuralDecisions.nodes goal.1} atoms={p.atomCount} remaining={compact.atomCount} components={bins.length} bothAnswers=true"

private def arrows : IO Unit := do
  let raw : Directed.Row 0 Nat := [Directed.raw 7]
  let pair : E := .lam (.lam (.pair (.var 1) (.var 0)))
  let arr := fun a b c d : T => Ty.arrow a [] (.arrow b [] (.pair c d) []) []
  let u := Ty.union int str
  let variants : List T := [arr int str int str, arr str int str int, arr int str str int,
    arr int int u u, arr int str u u, arr str int u int,
    .arrow int raw (.arrow str [] (.pair int str) []) [],
    .arrow int [] (.arrow str raw (.pair int str) raw) raw]
  let mut accepted := 0
  let mut rejected := 0
  let mut free := 0
  for a in variants do
    for b in variants do
      for c in variants do
        for d in variants do
          let goal : C := (.inter (.union a b) (.union c d), [])
          let expected := (resolve sig .full pair goal []).decided
          let some (p, _) := Spine.constraints sig .full [] 2 (.pair (.var 1) (.var 0))
              (.require 0 goal) 0 | throw (IO.userError "missing arrow constraints")
          let actual := (Symbolic.resolve sig .full ⟨0, some 2⟩ pair goal []).decided
          let narrow := Spine.decide (some 0) p
          unless expected.isSome && expected == actual && expected == some (p.solve (.isolated _))
              && expected == Spine.decide none p && (narrow.isNone || narrow == expected) do
            throw (IO.userError s!"arrow mismatch at {accepted+rejected}")
          if expected == some true then accepted := accepted+1 else rejected := rejected+1
          if narrow.isSome then free := free+1
  IO.println s!"arrows={accepted+rejected} yes={accepted} no={rejected} noTable={free}"

private def flows : IO Unit := do
  let mut count := 0
  let mut accepted := 0
  let lo := fun (i : Fin 3) t => Circuit.atom (Bound.lo i ((t, []) : C))
  let hi := fun (i : Fin 3) t => Circuit.atom (Bound.hi i ((t, []) : C))
  let raw : Directed.Row 0 Nat := [Directed.raw 7]
  let cases := [lo 0 int, hi 2 str, (lo 2 str).either (hi 0 str),
    ((lo 0 int).both (hi 1 str)).either ((hi 1 int).both (lo 2 int)),
    (lo 1 int).either ((lo 2 str).either (lo 0 int)),
    Circuit.both (.atom (.lo 2 ((.bottom, raw) : C))) (hi 0 .top),
    Circuit.both (.atom (.lo 1 ((.bottom, []) : C))) (hi 2 .top), .no]
  for mask in List.range 64 do
    let next := fun (i : Fin 3) => (List.finRange 3).filter fun j =>
      i != j && mask.testBit (i.val*2 + (if i < j then j.val-1 else j.val))
    let g := Flow.graph next
    let route := Components.destinations_routes g
    for p in cases do
      for q in cases do
        let r := p.both q
        let expected := r.solve g
        let actual := Components.solve route r.trim
        let limited := Components.decide route (some 1) r.trim
        unless expected == actual && (limited.isNone || limited == some expected) do
          throw (IO.userError s!"flow mismatch at {mask}, {count}")
        if expected then accepted := accepted+1
        count := count+1
  IO.println s!"flows={count} yes={accepted} no={count-accepted}"

-- Each of eight clauses excludes one assignment of three bits.
-- Exhaust their subsets and compare with independent truth tables.
private def formulas : IO Unit := do
  let lit := fun (i : Fin 3) (word : Nat) =>
    Circuit.atom (i, !word.testBit i.val)
  let clause := fun i => Circuit.either (lit 0 i) (.either (lit 1 i) (lit 2 i))
  let mut accepted := 0
  for mask in List.range 256 do
    let terms := ((List.range 8).filter mask.testBit).map clause
    let q := terms.foldr Circuit.both .yes
    let answer := (List.range 8).any fun bits => q.eval fun l => bits.testBit l.1.val == l.2
    let t := Demand.Boolean.target (Demand.Boolean.withClause 0 q)
    let actual := (Spine.method sig .full ⟨0, none⟩).tryShared
      Demand.Boolean.identity [] (.require 0 (t, []))
    unless actual == some answer do throw (IO.userError s!"truth table mismatch at {mask}")
    if answer then accepted := accepted+1
  IO.println s!"formulas=256 yes={accepted} no={256-accepted}"

def main : IO Unit := do
  for n in [2, 4, 6, 8, 16, 64, 256, 1024] do separated n
  for n in [2, 4, 8, 16, 32, 64] do curried n
  arrows
  flows
  formulas
