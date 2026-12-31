import Yulang.DemandPairScale
import Yulang.DemandReuseCost
import Yulang.DemandInterfaceExamples

/-! Check the integrated entry point, limiting the size of the
reference computations that would require exhaustive search. -/
open Yulang
open Demand RecursiveEffects SignedStructural
open Inference (Comp)
open Demand.Interface

private abbrev M := model 1 Nat
private abbrev C := Comp M
private abbrev T := Ty 1 Nat
private abbrev E := Expr Empty Nat (Fin 1)
private def sig : Empty → Signature M Nat := Empty.elim
private def zero : Symbolic.Limits := ⟨0, some 0⟩

private def instanceType (i : Nat) (bad : Bool) : C :=
  let v : T := .variant i (.base .int)
  let r : Directed.Row 1 Nat := [Directed.raw i]
  (.arrow v r (if bad then .base .str else v) r, [])

private def poly (n m : Nat) : IO Unit := do
  let slots := List.range m
  let body : E := Interface.Scale.tower 0 n
  let copies := slots.foldr (fun _ x => Expr.pair (.var 0) x) (.lit .int)
  let e := Expr.letE (.lam body) copies
  let some f := summarize sig body []
    | throw (IO.userError "no reusable form")
  let mut tests := 0
  let mut nodes := 0
  for i in slots do
    let goal := instanceType i false
    let some (v, c) := peel f.arity goal | throw (IO.userError "missing arrow")
    let (ok, count) := f.form.measure v c
    unless ok && f.single (some 0) goal == some true do
      throw (IO.userError "failed specialization")
    tests := tests + count
    nodes := nodes + (f.form.port.test c).nodeCount
  unless tests == 2*m && nodes == 3*m do
    throw (IO.userError "incorrect number of instantiation tests")
  for bad in [false, true] do
    let t := slots.foldr (fun i p => Ty.pair (instanceType i (bad && i+1 == m)).1 p)
      (.base .int)
    let next := Symbolic.plan sig (.limited 0) zero e (t, [])
    let newSize := Interface.Scale.planNodes next
    unless (next.solve []).decided == some (!bad) do throw (IO.userError "let decision")
    let mut old := "skipped"
    if n*m ≤ 16384 then
      let prior := compileWith sig (.limited 0) (Spine.method sig (.limited 0) zero) e [] (t, [])
      let oldSize := Interface.Scale.planNodes prior
      unless (prior.solve []).decided == some (!bad) && oldSize == newSize + 4*n*m do
        throw (IO.userError s!"prior n={n} m={m} old={oldSize} new={newSize}")
      old := toString oldSize
    if !bad then
      IO.println s!"let n={n} m={m} syntax={Interface.Scale.visits body} tests={tests} ports={nodes} priorPlan={old} newPlan={newSize} bothAnswers=true"

private def products (n : Nat) : IO Unit := do
  let t := PairScale.result n
  let goal := PairScale.goal n
  let (ok, count) := PairScale.form.measure (fun _ => PairScale.input) (t, [])
  let next := Symbolic.plan PairScale.sig .full zero (.lam PairScale.body) goal
  unless !ok && count == n + 2 && Interface.Scale.planNodes next == 1 &&
      (next.solve []).decided == some false do throw (IO.userError "direct decision")
  let mut old := "skipped"
  if n ≤ 10 then
    let (result, choices) := PairScale.count (PairScale.old n)
    unless result.decided == some false && choices == 2^(n+1) do
      throw (IO.userError "prior product count")
    old := toString choices
  IO.println s!"product n={n} target={StructuralDecisions.nodes t} choices={old} tests={count}"

def main : IO Unit := do
  for (n,m) in [(1,1), (8,64), (64,8), (128,128), (512,512)] do poly n m
  for n in [0, 4, 8, 10, 32, 128, 512, 1024] do products n
