import Yulang.DemandResult
import Yulang.DemandSeparation

/-!
A single let-bound identity with repeated, mixed, or incomparable clients.
Check the full expression under both policies, then report counts from the
planning stage alone. The last client in each negative case asks for an
arrow between two distinct tags.
-/

open Yulang
open RecursiveEffects SignedStructural Demand
open Inference (Comp)
open StructuralDecisions (checkSigned)

private abbrev C := Comp (model 0 Nat)
private abbrev E := Expr Empty Nat (Fin 0)
private def sig : Empty → Signature (model 0 Nat) Nat := Empty.elim

private def clients (n w : Nat) (bad : Bool) : List C :=
  (List.range n).map fun i =>
    let j := i % w
    let k := if bad && i + 1 == n then j + 1 else j
    (.arrow (DemandSeparation.tag 0 Nat j) [] (DemandSeparation.tag 0 Nat k) [], [])

private def result (policy : Policy) (ds : List C) : Option Bool :=
  let (body, ty) := ds.foldr (fun c (e, t) =>
    (Expr.pair (.var 0) e, SignedStructural.Ty.pair c.1 t))
    ((.lit .int, .base .int) : E × Ty 0 Nat)
  verdict (inferWith policy sig (.letE (.lam (.var 0)) body) (ty, []))

def main : IO Unit := do
  IO.println "uses tags full_kept limited_kept limited_charge"
  for n in [16, 64, 256] do
    for w in [1, 8, n] do
      let ds := clients n w false
      let invalid := clients n w true
      for policy in [Policy.full, .limited 8, .limited 0] do
        unless result policy ds == some true && result policy invalid == some false do
          throw (IO.userError s!"wrong decision at {n} uses of {w} tags")
      let exact := (targets ds).length
      let r := DemandFront.scan checkSigned (8 * n) (requests ds)
      unless exact == w && r.size == (Policy.select (.limited 8) ds).length &&
          w ≤ r.size && r.charged ≤ 8 * n do
        throw (IO.userError s!"wrong plan at {n} uses of {w} tags")
      IO.println s!"{n} {w} {exact} {r.size} {r.charged}"
