import Yulang.DemandRounds

/-! Compare the two interfaces. No certificate tape is supplied to the new solver. -/
namespace Yulang.Demand.ResolveExamples

open RecursiveEffects SignedStructural
open Inference (Comp)

private abbrev M := model 1 Nat
private abbrev E := Expr Unit Nat (Fin 1)
private abbrev C := Comp M
private abbrev T := Ty 1 Nat

private def sig : Unit → Signature M Nat := fun _ => ⟨7, [], .base .int, .base .int⟩
private def int : C := (.base .int, [])
private def str : C := (.base .str, [])
private def raw : C := (int.1, [Directed.raw 7])
private def idFn : E := .lam (.var 0)
private def arrow (x y : C) : C := (Comp.arrow M x y, [])
private def ii := arrow int int
private def ss := arrow str str
private def before (e : E) (c : C) := verdict (infer sig e c)
private def now (e : E) (c : C) := (resolve sig .full e c []).decided
private def auto (e : E) (c : C) := (automatic sig .full e c).decided

-- An intersection shares ONE witness. The union may select either arrow.
#guard before idFn (.union ii.1 ss.1, []) == none
#guard now idFn (.union ii.1 ss.1, []) == some true
#guard now idFn (.inter ii.1 ss.1, []) == some false
#guard now idFn (.inter ii.1 (.union ii.1 ss.1), []) == some true
#guard now idFn (.top, []) == none
#guard auto idFn (.top, []) == some true

-- Components cannot mix alternatives of the enclosing sum.
private def choices : T := .union (.pair int.1 str.1) (.pair str.1 int.1)
#guard before (.pair (.lit .int) (.lit .int)) (choices, []) == none
#guard now (.pair (.lit .int) (.lit .int)) (choices, []) == some false
#guard now (.pair (.lit .str) (.lit .int)) (choices, []) == some true
#guard now (.variant 1 (.lit .int)) (.inter (.variant 1 .top) (.variant 1 int.1), []) == some true
#guard now (.variant 2 (.lit .int)) (.union (.variant 1 int.1) (.variant 2 str.1), []) == some false

-- The direct beta case uses the meet of argument demands. Distinct
-- instances of a let-bound identity remain possible.
private def beta : E := .app idFn idFn
private def dup : E := .pair (.var 0) (.var 0)
private def bothIds : C := (.pair ii.1 ss.1, [])
#guard before beta ii == none
#guard now beta ii == some true
#guard now (.app (.lam dup) idFn) bothIds == some false
#guard now (.letE idFn dup) bothIds == some true
#guard now (.letE idFn dup) (bothIds.1, raw.2) == some true
#guard now (.app (.lam (.lit .int)) (.var 0)) int == none

-- One known input or one known function domain is sufficient.
private def higher : E := .lam (.lam (.app (.var 1) (.var 0)))
#guard now higher (arrow ii ii) == some true
#guard now higher (arrow ii ss) == some false
#guard now (.lam (.app (.var 0) idFn)) (arrow (arrow ii int) int) == some true
#guard now (.lam (.app (.var 0) idFn)) (arrow (arrow (arrow int str) int) int) == some false

-- Record width, shadowing and a missing field.
private def record : E := .record 1 (.lit .int) (.record 1 (.lit .str) .emptyRecord)
#guard before (.field 1 record) int == none
#guard now (.field 1 record) int == some true
#guard now (.field 1 record) str == some false
#guard now (.field 2 record) int == some false

-- Handler input discovery in both directions. An application action
-- has no principal hint. A resume use constrains its latent effects.
private def call : E := .request () (.lit .int)
private def shield : RowInference.Boundary Nat (Fin 1) := .protect 0 (fun _ => false)
private def debt : RowInference.Boundary Nat (Fin 1) := .release 0 (fun _ => false)
private def handle (x : E) : E := .handler () x (.var 0) (.var 0)
private def resume (x : E) : E := .handler () x (.var 0) (.app (.var 1) (.var 0))
private def action : E := .app idFn call
#guard before (handle call) int == none
#guard now (handle call) int == some true
#guard now (handle action) int == some true
#guard now (handle (.boundary shield action)) int == some false
#guard now (handle (.boundary debt action)) int == some false
#guard now (resume action) int == some false
#guard now (resume action) raw == some true

-- Exhausting a pool leaves a residual. Supplying the function type
-- demanded by the higher-order argument settles it without a tape.
private def applyInt : E := .letE (.lam (.app (.var 0) (.lit .int))) (.app (.var 0) idFn)
private def openCase : E := .pair (handle action) applyInt
private def pending := resolve sig .full openCase (.pair int.1 int.1, []) []
#guard pending.decided == none
#guard auto openCase (.pair int.1 int.1, []) == some true
#guard (pending.resume [str]).decided == none
#guard (pending.resume [str, ii]).decided == some true
#guard (resolve sig .full openCase (.pair int.1 int.1, []) [str, ii]).decided == some true

-- A variable is a value but can have effects. The let can absorb
-- the effect in the outer call, leaving the inner lambda pure.
private def shared : E := .lam (.letE (.var 0) (.lam (.var 1)))
private def innerPure : C := arrow raw (ii.1, raw.2)
#guard now shared innerPure == some true
#guard now (.lam (.lam (.var 1))) innerPure == some false
#guard now shared (arrow raw ii) == some false
#guard now (.letE (.var 0) (.lit .int)) int == some false

-- Two singleton rounds cannot jointly populate nested holes.
private def nested : Plan Nat :=
  .need fun a => .need fun b => .guard (a == 1 && b == 2)
#guard ((nested.solve [1]).resume [2]).decided == none
#guard ((nested.solve [1]).resume [1, 2]).decided == some true

-- The same obstruction on closed terms. The outer call needs
-- int → int. The inner call producing its argument can use str → (int → int).
private def makeId : E :=
  .letE (.lam (.app (.var 0) (.lit .str))) (.app (.var 0) (.lam idFn))
private def twice : E :=
  .letE (.lam (.app (.var 0) (.lit .int))) (.app (.var 0) makeId)
#guard ((resolve sig .full twice int [ii]).resume [arrow str ii]).decided == none
#guard (resolve sig .full twice int [ii, arrow str ii]).decided == some true
#guard ((automatic sig .full twice int).resume [ii, arrow str ii]).decided == some true

end Yulang.Demand.ResolveExamples
