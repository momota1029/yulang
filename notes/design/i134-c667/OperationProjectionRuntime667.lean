import OperationProjection667
open Dots.I134.C667 Yulang.Effects

def check (text : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ text) else throw (IO.userError text)

def test [BEq α] (l r : List α) : Bool := l.all r.contains

abbrev OpKey := OperationKey (String × String) String String
abbrev OpOcc := Occurrence OpKey

def mk (path op arg : String) (scopes : List Nat := []) : OpOcc :=
  ⟨⟨(path,"flip"),op,[arg]⟩,scopes⟩

def main : IO Unit := do
  let coin := mk "entry.yu" "coin" "Bool"
  let die := mk "entry.yu" "die" "Bool"
  let diffType := mk "entry.yu" "coin" "Nat"
  let differentPath := mk "shadow.yu" "coin" "Bool"
  let held := mk "entry.yu" "coin" "Bool" [2,7]
  let reversed := mk "entry.yu" "coin" "Bool" [7,2]
  check "same family and argument can hide a different operation at the coarse level"
    (test (familyRow [coin]) (familyRow [die]) && !test [coin] [die])
  check "family projection does not discard type arguments"
    (!test (familyRow [coin]) (familyRow [diffType]))
  check "same printed family name in another source path is still a different key"
    (!test (familyRow [coin]) (familyRow [differentPath]))
  check "family projection does not discard occurrence barriers"
    (!test (familyRow [held]) (familyRow [coin]))
  check "family projection retains the order within a barrier stack"
    (!test (familyRow [held]) (familyRow [reversed]))
  check "when chosen operation is kept, repeats and reordering leave exact inclusion"
    (test [coin,held,coin] [held,coin] && test (familyRow [coin,held,coin]) (familyRow [held,coin]))
  check "capturing one operation does not remove its unhandled sibling"
    (captured [coin.key] [coin,die] == [coin] && residual [coin.key] [coin,die] == [die])
  check "coarse captured-family membership is not the precise operation coverage test"
    (captured [(familyOccurrence coin).key] (familyRow [coin,die]) ==
      familyRow [coin,die] && residual [coin.key] [coin,die] != [])
