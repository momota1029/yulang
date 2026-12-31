import Yulang.DemandDecide

/-! Distinguish successful summary use from a successful fallback. -/
namespace Yulang.Demand.Interface.Examples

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
private def debt : RowInference.Boundary Nat (Fin 1) := .release 0 Directed.allowNone
private def owing := raw.map (Directed.release 0 Directed.allowNone)
private def arr (a b : T) : T := .arrow a [] b []
private def ii := arr int int
private def ss := arr str str
private def ask (t : T) : Plan C := .require 0 (t, [])
private def zero : Symbolic.Limits := ⟨0, some 0⟩
private def atType (e : E) (t : T) := attempt sig zero (.lam e) [] (ask t)
private def run (e : E) (t : T) := (Symbolic.resolve sig .full zero e (t, []) []).decided

-- The body must be typable even when no consumer inspects the output.
private def good : E := .branch (.lit .bool) (.var 0) (.var 0)
private def bad : E := .branch (.lit .str) (.var 0) (.var 0)
#guard atType good .top == some true
#guard atType bad .top == some false
#guard attempt sig zero (.lam bad) [] (.done []) == some false
#guard atType (.lam good) (arr int .top) == some true
#guard atType (.lam bad) (arr int .top) == some false
#guard atType (.app (.lam (.lit .int)) bad) ii == some false
#guard run (.letE (.lam bad) (.lit .int)) int == some false
#guard run (.letE (.lam good) (.lit .int)) int == some true


-- The same two uses demand incompatible monomorphic instances.
private def copies : E := .pair (.var 0) (.var 0)
private def prepared (t : T) := do
  let f ← (method sig .full zero).prepare (.lam good) []
  f.answer (t, [])
#guard prepared ii == some true
#guard prepared ss == some true
#guard prepared (arr int str) == some false
#guard attempt sig ⟨0, none⟩ (.lam good) [] (.joint (ask ii) (ask ss)) == some false
#guard run (.letE (.lam good) copies) (.pair ii ss) == some true
#guard run (.app (.lam copies) (.lam good)) (.pair ii ss) == some false
#guard run (.letE (.lam good) copies) (.pair ii (arr int str)) == some false

-- Keep type and effect tests in the alternative that supplied them.
private def twice (a b : T) := Ty.arrow a raw (.pair b b) []
private def wrongType : T := .arrow int [] (.pair str str) []
private def right : T := .arrow int raw (.pair int int) raw
#guard atType copies (twice int int) == some false
#guard atType copies right == some true
#guard attempt sig ⟨0, none⟩ (.lam copies) [] (ask (.union (twice int int) wrongType)) == some false
#guard atType copies (.union right wrongType) == some true
#guard atType copies (arr int (.union (.pair str int) (.pair int str))) == some false
#guard atType copies (arr int (.union (.pair str str) (.pair int int))) == some true
#guard atType (.variant 2 copies) (arr int (.variant 2 (.pair int int))) == some true
#guard atType (.fst (.pair (.var 0) (.request () (.var 0)))) ii == some false
#guard atType (.snd (.pair (.var 0) (.lit .str))) (arr int str) == some true

-- Different timing for argument effects, ordinary let and resumption.
private def req : E := .request () (.var 0)
#guard atType (.app (.lam (.lit .int)) req) ii == some true
#guard atType (.letE req (.lit .int)) ii == some false
#guard atType (.letE req (.var 0)) (.arrow int [] str raw) == some true
#guard atType (.boundary debt req) (.arrow int [] str owing) == some true
#guard atType (.boundary debt req) (.arrow int [] str raw) == some false
#guard atType (.handler () req (.var 0) (.lit .str)) (arr int str) == some true
#guard atType (.handler () (.boundary debt req) (.var 0) (.lit .str)) (arr int str) == some false
private def resume (a : E) : E := .handler () (.var 0) (.var 0) (.app (.var 1) a)
#guard atType (resume (.lit .str)) ii == some true
#guard atType (resume (.lit .int)) ii == some false
#guard atType (resume (.lit .str)) (.arrow int raw int []) == some false
#guard atType (resume (.lit .str)) (.arrow int raw int raw) == some true


-- Different slot orders and a captured arrow with both kinds of effect.
#guard atType (.lam (.pair (.var 1) (.var 0))) (arr int (arr str (.pair int str))) == some true
#guard atType (.lam (.pair (.var 1) (.var 0))) (arr int (arr str (.pair str int))) == some false
private def call : E := .lam (.app (.var 1) (.var 0))
private def captured (r u : Directed.Row 1 Nat) :=
  attempt sig zero call [some (.arrow int raw bool r, owing)] (ask (.arrow int raw bool u))
#guard captured raw (owing ++ raw) == some true
#guard captured raw owing == some false
#guard captured [] [] == some false
#guard attempt sig zero call [none] (ask ii) == none

-- Opaque locals, a higher-order input and an exhausted fork allowance
-- must decline. The checked compiler can still use the original path.
private def indirect : E := .letE copies (.fst (.var 0))
#guard atType indirect ii == none
#guard run (.lam indirect) ii == some true
#guard atType (.letE copies (.lit .int)) ii == some true
#guard atType (.app (.var 0) (.lit .int)) (arr ii int) == none
#guard run (.lam (.app (.var 0) (.lit .int))) (arr ii int) == some true
private def choices : Plan C := .fork fun b => if b then ask ii else ask ss
#guard attempt sig zero (.lam good) [] choices == none
#guard attempt sig ⟨1, none⟩ (.lam good) [] choices == some true
#guard attempt sig zero (.lam good) [] (.need fun _ => ask ii) == none


-- A failed prefix stays on the old strategy through consecutive
-- lambdas. The inner expression is a new opportunity.
private def oldRoute := (method sig .full zero).afterPrefix (.lam good)
#guard oldRoute.tryShared (.lam good) [] (ask ii) == none
#guard (oldRoute.afterPrefix (.lam good)).tryShared (.lam good) [] (ask ii) == none
#guard (oldRoute.afterPrefix good).tryShared (.lam good) [] (ask ii) == some true
#guard run (.lam (.lam (.app (.var 1) (.var 0)))) (arr ii ii) == some true
#guard run (.lam (.lam (.app (.var 1) (.var 0)))) (arr ss ii) == some false

-- Absolute levels for local entries coexist with de Bruijn slots.
private def nested : E := .letE (.var 0) (.letE (.lit .str)
  (.letE (.lit .bool) (.pair (.var 2) (.pair (.var 1) (.pair (.var 0) (.var 3))))))
#guard atType nested (arr int (.pair int (.pair str (.pair bool int)))) == some true
#guard atType nested (arr int (.pair int (.pair bool (.pair str int)))) == some false

end Yulang.Demand.Interface.Examples
