import Yulang.OpenSource

/-!
Closed typing witnesses and short-circuiting of clause alternatives.
A witness need not be the most general instance of the expression.
-/

open Yulang Inference OpenGraph SignedStructural

private def good (name : String) (e : Expr) (expected : Option (Ty 1 Nat) := none) : IO Unit := do
  match Witness.infer 1 Nat e with
  | .found v =>
    if let some t := expected then
      unless StructuralDecisions.equivalentSigned v t do
        throw <| IO.userError s!"wrong witness for {name}"
    IO.println s!"typed {name}"
  | .unsat => throw <| IO.userError s!"rejected {name}"
  | .residual => throw <| IO.userError s!"no witness for {name}"

private def reject (e : Expr) : IO Unit := do
  let .unsat := Witness.infer 1 Nat e | throw <| IO.userError "missing rejection"

private def choices : Nat → Formula Empty
  | 0 => .top
  | n + 1 => .and (.or .top .top) (choices n)

def main : IO Unit := do
  let i := Expr.lit .int
  let s := Expr.lit .str
  let id := Expr.lam (.var 0)
  good "literal" i (some (.base .int))
  good "identity" id
  good "application" (.app id i) (some (.base .int))
  good "branch" (.branch (.lit .bool) i s) (some (.union (.base .int) (.base .str)))
  good "product" (.pair i s) (some (.pair (.base .int) (.base .str)))
  good "nested product and tag" (.pair (.variant 1 (.pair s i)) i)
    (some (.pair (.variant 1 (.pair (.base .str) (.base .int))) (.base .int)))
  good "projection" (.fst (.pair s i)) (some (.base .str))
  good "tag" (.variant 7 i) (some (.variant 7 (.base .int)))
  good "two instantiations" (.letE id (.pair (.app (.var 0) i) (.app (.var 0) s)))
    (some (.pair (.base .int) (.base .str)))
  reject (.var 0)
  reject (.app i i)
  reject (.branch i i i)
  let .residual := Witness.infer 1 Nat (.recordDefault 1 .emptyRecord i)
    | throw <| IO.userError "unsupported optional field"
  let .found true := Search.visit (choices 50) (fun _ => .found true)
    | throw <| IO.userError "expected first of 2^50 choices"
  let alt : Formula Empty := .or .top (.tyLe .bottom .top)
  let .found true := Search.visit alt (fun c => if c.atoms.isEmpty then .residual else .found true)
    | throw <| IO.userError "stopped at inconclusive clause"
  IO.println "3 rejections, optional field deferred, first of 2^50 choices, residual then witness"
