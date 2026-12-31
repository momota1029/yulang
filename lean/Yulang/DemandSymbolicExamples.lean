import Yulang.DemandDecide
import Yulang.DemandGraph
import Yulang.DemandObstruction

/-! Regressions distinguish direct symbolic decisions from fallback.
Use concrete signed rows even when only the value type changes. -/
namespace Yulang.Demand.SymbolicExamples

open RecursiveEffects SignedStructural
open Inference (Comp)

private abbrev M := model 1 Nat
private abbrev E := Expr Unit Nat (Fin 1)
private abbrev T := Ty 1 Nat
private abbrev C := Comp M
private abbrev P := Plan C
private def sig : Unit → Signature M Nat := fun _ => ⟨7, [], .base .int, .base .int⟩
private def int : T := .base .int
private def str : T := .base .str
private def bool : T := .base .bool
private def raw : Directed.Row 1 Nat := [Directed.raw 7]
private def shield : RowInference.Boundary Nat (Fin 1) := .protect 0 (fun _ => false)
private def debt : RowInference.Boundary Nat (Fin 1) := .release 0 (fun _ => false)
private def protectedRow := raw.map (Directed.protect 0 (fun _ => false))
private def debtRow := raw.map (Directed.release 0 (fun _ => false))

private def arr (a b : T) : T := .arrow a [] b []
private def ii := arr int int
private def ss := arr str str
private def choices : T := .union ii ss
private def idFn : E := .lam (.var 0)
private def ask (t : T) : P := .require 0 (t, [])
private def direct (e : E) (p : P) (n := 12) :=
  Symbolic.tryShared sig .full ⟨n, none⟩ e [] p
private def atType (e : E) (t : T) := direct e (ask t)
private def run (e : E) (t : T) :=
  (Symbolic.automatic sig (.limited 0) ⟨16, some 16⟩ e (t, [])).decided

-- A shared input can require a genuine join. Combining the lower
-- bound from one alternative with the upper from another is invalid.
#guard atType idFn (.inter choices ii) == some true
#guard atType idFn (.inter choices (arr bool bool)) == some false
#guard atType idFn (.inter (arr int (.union int str)) (arr str (.union int str))) == some true
#guard atType idFn (.union (arr int str) (arr str int)) == some false
#guard direct idFn (.joint (ask ii) (ask ss)) == some false
#guard direct idFn (.fork fun b => if b then ask ii else ask ss) 0 == none
#guard direct idFn (.fork fun b => if b then ask ii else ask ss) 1 == some true
#guard direct idFn (.require 1 (ii, [])) == none
#guard direct idFn (.need fun _ => ask ii) == none
#guard atType idFn .top == none
#guard run idFn .top == some true
#guard direct (.lam (.var 1)) (.done []) == none
#guard run (.lam (.var 1)) .top == some false

-- A choice in the producer must be accounted for in the same budget
-- as a choice in the consumer. Each reachable branch spends its share.
private def dup : E := .lam (.pair (.var 0) (.var 0))
private def product : T := .union (.pair int int) (.pair str str)
private def asks : P := .fork fun b => ask (arr (if b then int else str) product)
#guard direct dup asks 2 == none
#guard direct dup asks 3 == some true
#guard atType dup (arr int (.union (.pair str int) (.pair int str))) == some false
#guard atType (.lam (.branch (.lit .bool) (.var 0) (.lit .int)))
  (arr int int) == some true
#guard atType (.lam (.variant 0 (.var 0))) (arr str (.variant 0 int)) == some false
#guard atType (.lam (.letE (.var 0) (.var 0))) (.inter ii ss) == some false

-- A captured monomorphic function fixes the domain of its use.
private def applyOuter : E := .lam (.app (.var 1) (.var 0))
#guard direct applyOuter (ask choices) == none
#guard Symbolic.tryShared sig .full ⟨0, some 0⟩ applyOuter [some (ii, [])]
  (ask choices) == some true
#guard Symbolic.tryShared sig .full ⟨0, some 0⟩ applyOuter [some (ii, [])]
  (ask (.inter ii ss)) == some false
#guard run (.lam applyOuter) (arr ii choices) == some true
#guard run (.lam applyOuter) (arr ii (.inter ii ss)) == some false

-- Effects apply to computations on both sides of an arrow.
private def call : E := .request () (.var 0)
private def handled : E := .handler () call (.var 0) (.var 0)
#guard atType idFn (.arrow int raw int []) == some false
#guard atType idFn (.arrow int raw int raw) == some true
#guard atType idFn (.inter (.arrow int raw int raw) ii) == some false
#guard atType (.lam call) ii == some false
#guard atType (.lam call) (.arrow int [] int raw) == some true
#guard atType (.lam (.boundary shield call)) (.arrow int [] int protectedRow) == some true
#guard atType (.lam (.boundary debt call)) (.arrow int [] int debtRow) == some true
#guard atType (.lam (.boundary debt call)) (.arrow int [] int protectedRow) == some false
#guard atType (.lam handled) ii == some true

-- A three-way choice must retain a shared witness. Each pair of upper
-- requirements permits the unused third tag. All three together fail.
private def oneOf : T :=
  .union (arr int .top) (.union (arr str .top) (arr bool .top))
private def exclude (a b : T) := arr .bottom (.union a b)
private def two : T := .inter oneOf (.inter (exclude str bool) (exclude int bool))
private def allThree : T := .inter two (exclude int str)
#guard atType idFn two == some true
#guard atType idFn allThree == some false
#guard Symbolic.tryShared sig .full ⟨0, some 64⟩ idFn [] (ask allThree) == none
#guard run idFn allThree == some false
#guard run idFn two == some true

-- A flow cycle identifies the two slots up to mutual subtyping.
private def cycle : Flow Bool := ⟨fun _ _ => true, fun _ => rfl, fun _ _ => rfl⟩
private def bounds (r : Directed.Row 1 Nat) : Circuit (Bound Bool C) :=
  .both (.atom (.lo true (int, raw))) (.atom (.hi false (int, r)))
#guard (bounds []).solve (.isolated Bool)
#guard !(bounds []).solve cycle
#guard (bounds raw).solve cycle

-- The only path from 0 to 2 goes through 1. The cycle at 1 cannot
-- hide the upper constraint. Slot 3 remains independent.
private def next : Fin 4 → List (Fin 4)
  | 0 => [1]
  | 1 => [0, 2]
  | _ => []

private def mixed (upper : T) : Circuit (Bound (Fin 4) C) :=
  .both (.either (.atom (.lo 0 (int, raw))) (.atom (.lo 1 (str, []))))
    (.both (.atom (.hi 2 (upper, []))) (.atom (.lo 3 (.top, raw))))
#guard (Flow.graph next).reach 0 2
#guard !(Flow.graph next).reach 2 0
#guard (mixed int).solve (.isolated (Fin 4))
#guard !(mixed int).solve (.graph next)
#guard (mixed str).solve (.graph next)
#guard run (.app (.lam (.lit .int)) (.var 0)) int == some false

end Yulang.Demand.SymbolicExamples
