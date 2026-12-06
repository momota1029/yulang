import OperationCoverage667
open Dots.I134.C667 Yulang.Effects

def check (text : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ text) else throw (IO.userError text)

abbrev Op := OperationKey (String × String) String String
def mk (op : String) (scopes : List Nat := []) (arg := "Bool") : Occurrence Op :=
  ⟨⟨("entry.yu","flip"),op,[arg]⟩,scopes⟩

def main : IO Unit := do
  let coin := mk "coin"
  let die := mk "die"
  let heldDie := mk "die" [8]
  let ty := mk "coin" [] "Nat"
  let handled := [coin.key]
  let coarse := shown handled
  let row := [coin,die,die,heldDie,ty]
  check "two repeated omitted operations produce exactly two coarse-only occurrences"
    ((captured coarse (familyRow row)).length == 3 &&
      (captured handled row).length == 1 &&
      (row.filter (fun o => decide (spurious handled o))).length == 2)
  check "a barred sibling is neither captured nor counted as a coarse-only loss"
    ((decide (spurious handled heldDie)) == false &&
      residual coarse (familyRow [heldDie]) == familyRow [heldDie])
  check "different type arguments remain visible in both residual rows"
    (residual coarse (familyRow [ty]) == familyRow [ty] &&
      residual handled [ty] == [ty])
  check "coarse handling underapproximates residual operations without full coverage"
    (residual coarse (familyRow [coin,die,heldDie]) == familyRow [heldDie] &&
      familyRow (residual handled [coin,die,heldDie]) == familyRow [die,heldDie])
  let full := [coin.key,die.key]
  check "coverage commutes for captured order and multiplicity, with a protected occurrence retained"
    (captured (shown full) (familyRow row) == familyRow (captured full row))
  check "coverage commutes for the residual list without erasing the unrelated argument"
    (residual (shown full) (familyRow row) == familyRow (residual full row) &&
      residual full row == [heldDie,ty])
  check "an absent handling family creates no accidental discrepancy"
    (captured (shown ([] : List Op)) (familyRow row) == [] &&
      captured [] row == [])
  check "a hidden operation alone can disappear from the wrongly coarse residual"
    (residual coarse (familyRow [die]) == [] && residual handled [die] == [die])
