import Yulang.DemandDecide
import Yulang.DemandDagProduct
import Yulang.DemandDagPolarInputs
import Yulang.DemandDagPolarOutput
import Yulang.DemandDagBranches
import Yulang.DemandDagCost

/-! Graph sharing, independent instances and path-sensitive assumptions. -/
namespace Yulang.Demand.Interface.Dag.Examples

open RecursiveEffects SignedStructural
open Inference (Comp)

private abbrev M := model 1 Nat
private abbrev E := Expr Unit Nat (Fin 1)
private abbrev T := Ty 1 Nat
private abbrev C := Comp M
private def sig : Unit → Signature M Nat := fun _ => ⟨7, [], .base .int, .base .str⟩
private def int : T := .base .int
private def str : T := .base .str
private def bool : T := .base .bool
private def raw : Directed.Row 1 Nat := [Directed.raw 7]
private def owing := raw.map (Directed.release 0 Directed.allowNone)
private def arr (a b : T) : T := .arrow a [] b []
private def ii := arr int int
private def ss := arr str str
private def ask (t : T) : Plan C := .require 0 (t, [])
private def zero : Symbolic.Limits := ⟨0, some 0⟩
private def atType (e : E) (t : T) := Dag.attempt sig zero (.lam e) [] (ask t)
private def run (e : E) (t : T) := (Symbolic.resolve sig .full zero e (t, []) []).decided

private def count (e : E) := (Dag.summarize sig e []).map fun f => f.graph.arena.size
private def copies : E := .pair (.var 0) (.var 0)
private def twice : E := .pair copies copies
private def i2 : T := .pair int int
private def s2 : T := .pair str str
private def work (t : T) := do
  let g := (← Dag.summarize sig twice []).graph
  let (_, n) ← g.project (g.port.out.test t)
  return n

#guard count twice == some 2
#guard count (.letE copies copies) == some 2
#guard count (.branch (.lit .bool) copies copies) == some 1
#guard count (.pair (.variant 1 (.var 0)) (.variant 1 (.var 0))) == some 2
#guard count (.pair (.variant 1 (.var 0)) (.variant 2 (.var 0))) == some 3
#guard work (.pair i2 i2) == some 2
#guard work (.pair i2 s2) == some 3
#guard atType twice (arr int (.pair i2 i2)) == some true
#guard atType twice (arr int (.pair i2 s2)) == some false
#guard atType twice (arr int (.union (.pair i2 s2) (.pair s2 i2))) == some false
#guard atType twice (arr int (.union (.pair s2 i2) (.pair i2 i2))) == some true

-- Sharing an output must preserve the guards of both occurrences.
private def impossible : E := .branch (.lit .str) copies copies
#guard count (.branch (.lit .bool) copies impossible) == some 1
#guard atType (.branch (.lit .bool) copies impossible) (arr int i2) == some false
#guard atType (.letE impossible (.lit .int)) ii == some false
private def checked : E := .letE copies (.branch (.var 0) (.var 0) (.var 0))
private def fromGuard := do
  let g := (← Dag.summarize sig checked []).graph
  let (_, n) ← g.project (g.port.out.test bool)
  return (g.guardWork, n)
#guard fromGuard == some (1, 0)
#guard atType checked (arr int .top) == some false

-- Projection retains the effects of both coordinates.
private def selectedBody : E := .letE (.pair (.var 0) (.request () (.var 0))) (.fst (.var 0))
#guard atType selectedBody ii == some false
#guard atType selectedBody (.arrow int [] int raw) == some true
#guard atType selectedBody (.arrow str [] str raw) == some false
#guard atType (.app (.lam (.snd (.var 0))) (.pair (.lit .str) (.var 0))) ii == some true
#guard atType (.letE twice (.fst (.snd (.var 0)))) ss == some true
#guard atType (.letE copies (.fst (.var 0))) (arr int str) == some false
#guard atType (.fst (.var 0)) (arr i2 int) == none
private def resume (a : E) : E := .handler () copies (.var 0) (.app (.var 1) a)
#guard atType (resume (.lit .str)) (arr int i2) == some true
#guard atType (resume (.lit .int)) (arr int i2) == some false
#guard atType (resume (.lit .str)) (.arrow int raw i2 []) == some false
#guard atType (.handler () copies (.var 0) (.var 2)) (.arrow int raw .top []) == some false

-- One assignment for a shared use. A fresh instance at each value let use.
private def ident : E := .letE copies (.snd (.var 0))
private def fork : Plan C := .fork fun side => if side then ask ii else ask ss
#guard Dag.attempt sig zero (.lam ident) [] (.joint (ask ii) (ask ss)) == some false
#guard Dag.attempt sig zero (.lam ident) [] fork == none
#guard Dag.attempt sig ⟨1, none⟩ (.lam ident) [] fork == some true
#guard run (.letE (.lam ident) copies) (.pair ii ss) == some true
#guard run (.app (.lam copies) (.lam ident)) (.pair ii ss) == some false

private abbrev A := Circuit (Test (Unit ⊕ Nat) 1 Nat)
private def lookup (_ : Nat) : Option (Port (Unit ⊕ Nat) 1 Nat) :=
  some ⟨.slot (.inl ()), .slot (.inl ())⟩
private def value (t : T) : A := .atom (.value (.inr 0) t)
private def row (r : Directed.Row 1 Nat) : A := .atom (.row (.inr 0) r)
private def symbolic (p : A) := do
  let (q, _, n) ← discharge lookup 1 p
  return (q.eval (Test.check (fun _ => (int, owing))), n)
private def fixed := evaluate lookup 1 (fun _ => (int, owing))
private def bad := value str
private def good := value int
private def above := raw.map (Directed.protect 0 Directed.allowNone)

-- Positive assumptions cannot escape a choice. A concrete true or false can.
#guard symbolic (.both (.either bad good) bad) == some (false, 3)
#guard fixed (.both (.either bad good) bad) == some (false, 2)
#guard symbolic (.either bad bad) == some (false, 2)
#guard fixed (.either bad bad) == some (false, 1)
#guard fixed (.either (.both good bad) good) == some (true, 2)
#guard symbolic (.both good (.both good good)) == some (true, 1)
#guard symbolic (.both (row owing) (row above)) == some (false, 2)
#guard fixed (.both (row owing) (row above)) == some (false, 2)
#guard fixed (.both (row owing) (row owing)) == some (true, 1)
#guard fixed (.both good (row owing)) == some (true, 2)
#guard (discharge lookup 0 good).isNone
#guard (discharge (fun _ => none) 1 good).isNone
#guard (discharge lookup 1 (.atom (.lo (.inr 0) (int, [])))).isNone
#guard (evaluate lookup 0 (fun _ => (int, [])) good).isNone
#guard evaluate lookup 0 (fun _ => (int, [])) (.either .yes good) == some (true, 0)

-- A union in a domain has the opposite polarity to a union of arrows.
private def polar : T := .inter (arr (.union int str) .top) (arr int .top)
example : Polar false polar := by simp [polar, arr, int, str, Polar]
example : ¬Polar false (.union ii ss) := by simp [Polar]
#guard atType ident polar == some true
#guard atType ident (.inter ii ss) == some false
#guard atType ident (.union ii ss) == some true
#guard atType ident (.inter (arr (.union int str) .top) ii) == some false

end Yulang.Demand.Interface.Dag.Examples
