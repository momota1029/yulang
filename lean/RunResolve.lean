import Yulang.DemandScale

/-!
Reproducible stress checks for search structure. No wall-clock thresholds.
Only compute the full combination count on small *plans*, never by
enumerating those combinations.
-/

open Yulang
open Demand Demand.Scale RecursiveEffects

private def run (e : E) (t : T) := (automatic sig .full e (t, [])).decided

private def independent (n : Nat) : IO Unit := do
  let bad := chain (.lit .str) n
  let ok := chain (.lit .int) n
  let (answer, visits) := bad.survey
  unless answer.decided == some false && visits == n + 1 &&
      bad.combinations == 2 ^ n && ok.survey.2 == n + 1 &&
      (ok.solve []).decided == some true && (bad.solve []).decided == some false do
    throw (IO.userError s!"unexpected search at {n} independent choices")
  IO.println s!"independent={n} distributed=2^{n} visited={visits}"

private def underLet (n : Nat) : IO Unit := do
  let idFn : E := .lam (.var 0)
  let ii : T := .arrow (.base .int) [] (.base .int) []
  let t := (List.range n).foldr (fun _ r => SignedStructural.Ty.pair target r) ii
  unless run (.letE idFn (items (.lit .str) n)) (goal n) == some false &&
      run (.letE idFn (items (.var 0) n)) t == some true do
    throw (IO.userError s!"unexpected result under let at {n}")
  IO.println s!"under_let={n} bad=rejected use=accepted"

-- Both sides of every union demand the same let-bound variable.
-- Only the final union has no acceptable instance of the identity.
private def uses (n : Nat) : IO Unit := do
  let int : T := .base .int
  let str : T := .base .str
  let choice := fun a b : T => SignedStructural.Ty.union (.variant 1 a) (.variant 1 b)
  let ok := choice (.arrow int [] int []) (.arrow str [] str [])
  let use : E := .variant 1 (.var 0)
  let body := (List.range n).foldr (fun _ r => Expr.pair use r) use
  let e := Expr.letE (.lam (.var 0)) body
  let goalFor := fun last => (List.range n).foldr (fun _ r => SignedStructural.Ty.pair ok r) last
  let t := goalFor (choice int str)
  let p := compile sig .full e [] (t, [])
  let (answer, visits) := p.survey
  unless answer.decided == some false && visits == 3 * n + 4 && run e t == some false &&
      run e (goalFor ok) == some true && p.combinations == 2 ^ (n + 1) do
    throw (IO.userError s!"unexpected polymorphic search at {n}")
  IO.println s!"polymorphic={n + 1} visited={visits}"

private def repeatTarget (unit : T) : Nat → T
  | 0 => unit
  | n + 1 => .inter unit (repeatTarget unit n)

private def lazyProducts (n : Nat) : IO Unit := do
  let int := (SignedStructural.Ty.base .int : T)
  let str := (SignedStructural.Ty.base .str : T)
  let pair := repeatTarget (.union (.pair int str) (.pair str int)) (n - 1)
  let variant := repeatTarget (.union (.variant 1 int) (.variant 2 str)) (n - 1)
  let fn := repeatTarget (.union (.arrow int [] int []) (.arrow str [] str [])) (n - 1)
  unless run (.pair (.lit .int) (.lit .str)) pair == some true &&
      run item variant == some true && run (.lam (.var 0)) fn == some true do
    throw (IO.userError s!"no solution on the first path at width {n}")
  IO.println s!"intersections={n} first_path=pair,tag,arrow"

private def retry (n : Nat) : IO Unit := do
  let applyInt : E := .letE (.lam (.app (.var 0) (.lit .int))) (.app (.var 0) (.lam (.var 0)))
  let e := items applyInt n
  let t := goal n
  let pending := resolve sig .full e (t, []) []
  let int := (SignedStructural.Ty.base .int : T)
  let pool : List C := [(.arrow int [] int [], [])]
  let .pending rest := pending | throw (IO.userError "expected a suspended choice")
  unless rest.terminals == 1 && (pending.resume pool).decided == some true &&
      run e t == some true && (resolve sig .full e (t, []) pool).decided == some true do
    throw (IO.userError s!"replay disagrees at {n} previous factors")
  IO.println s!"settled={n} residual={rest.terminals} resumed=true"

def main : IO Unit := do
  for n in [16, 64, 256, 1024] do
    independent n
    underLet n
    uses n
    retry n
  for n in [8, 20, 36] do
    lazyProducts n
