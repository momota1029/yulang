import Yulang.DemandResult
import Yulang.DemandSeparation

/-! Executable checks for the query interface, including unresolved paths. -/
namespace Yulang.Demand.Examples

open RecursiveEffects SignedStructural
open Inference (Comp)

private abbrev M := model 1 Nat
private abbrev E := Expr Unit Nat (Fin 1)
private abbrev C := Comp M

private def sig : Unit → Signature M Nat := fun _ => ⟨7, [], .base .int, .base .int⟩
private def int : C := (.base .int, [])
private def raw : C := (.base .int, [Directed.raw 7])
private def idFn : E := .lam (.var 0)
private def call : E := .request () (.lit .int)
private def run (e : E) (c : C) := verdict (infer sig e c)

-- A strong use discharges a weaker use. The result of the let is a pair.
private def dup (v : E) : E := .letE v (.pair (.var 0) (.var 0))
#guard run (dup (.lit .int)) (.pair int.1 (.union int.1 (.base .str)), []) == some true
#guard run (dup (.lit .int)) (.pair int.1 (.base .str), []) == some false
#guard run (.letE (.var 0) (.lit .int)) int == some false
#guard run (.letE call (.lit .int)) int == some false
#guard run (.letE call (.lit .int)) raw == some true

-- One open trace, two free variables. Only equivalent demands on one
-- variable are contracted.
private def count (e : E) (c : C) : Option Nat :=
  ((summary sig e c).run []).map List.length
#guard count (.pair (.var 0) (.var 0)) (.pair int.1 .top, []) == some 1
#guard count (.pair (.var 0) (.var 1)) (.pair int.1 .top, []) == some 2

-- The identity has no finite ground basis. Its two incomparable demands
-- are both inferred from the result, with no type or branch certificate.
private def two : C :=
  (.pair (DemandSeparation.demand 1 Nat 3) (DemandSeparation.demand 1 Nat 8), [])
#guard run (dup idFn) two == some true
#guard run (dup idFn) (two.1, raw.2) == none
#guard check sig (dup idFn) (two.1, raw.2) [.inr false]
#guard !check sig (dup idFn) two [.inr false]

-- A syntactic variable can be an effectful computation. Its two uses
-- cannot justify selecting a pure plan for the definition.
private def effectParam : E := .lam (dup (.var 0))
private def views : Ty 1 Nat :=
  .pair (.union int.1 (.base .str)) (.union int.1 (.base .bool))
private def goal : C := (Comp.arrow M raw (views, raw.2), [])
#guard check sig effectParam goal [.inr true]
#guard !check sig effectParam goal [.inr false]

-- The argument bound eliminates an application choice. An invalid
-- guard must still be rejected even though synthesis returned a bound.
#guard run (.app idFn (.lit .int)) int == some true
#guard run (.app idFn call) raw == some true
#guard run (.app idFn call) int == some false
private def bad : E := .branch (.lit .int) (.lit .int) (.lit .int)
#guard (principal sig bad).isSome
#guard run (.app idFn bad) int == some false
#guard run (.app idFn (.var 0)) int == none

-- A protected request survives a shallow handler. The return and
-- operation bodies see different local binders.
private def protect : RowInference.Boundary Nat (Fin 1) := .protect 0 (fun _ => false)
private def protectedInt : C := (int.1, [Directed.protect 0 (fun _ => false) (Directed.raw 7)])
private def handle (x : E) : E := .handler () x (.var 0) (.var 0)
#guard run (.boundary protect call) protectedInt == some true
#guard run (.boundary protect call) raw == some false
#guard check sig (handle call) int [.inl raw]
#guard !check sig (handle (.boundary protect call)) int [.inl protectedInt]
#guard check sig (handle (.boundary protect call)) protectedInt [.inl protectedInt]

-- The field check still needs a record witness. Missing or spurious
-- certificate entries never turn into successful paths.
private def projection : E := .field 4 (.record 4 (.lit .int) .emptyRecord)
#guard run projection int == none
#guard check sig projection int [.inl int, .inl (.emptyRecord, [])]
#guard !check sig projection int [.inl int]

-- With zero comparison budget both views survive. With two charges per
-- entry the test of two identical demands is shared.
#guard (Policy.select (.limited 0) [int, int]).length == 2
#guard (Policy.select (.limited 2) [int, int]).length == 1
#guard verdict (inferWith (.limited 0) sig (dup idFn) two) == some true
#guard verdict (inferWith (.limited 0) sig (dup (.lit .int))
  (.pair int.1 (.base .str), [])) == some false

end Yulang.Demand.Examples
