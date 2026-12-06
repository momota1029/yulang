import MaximalFlow668
open Dots.I134.C668 Dots.I134.C667 Yulang.Effects Yulang.RowFlowSchemes

def check (text : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ text) else throw (IO.userError text)

def fork : Problem 3 := [(.var 0,.var 1),(.var 0,.var 2)]
def forkPin (repair : Bool) (i : Fin 3) : Option (Row (OperationKey Nat Nat Nat)) :=
  if i = 0 then none else if i = 1 then some [call 0] else
    some (if repair then [call 0,call 1] else [call 1])

def main : IO Unit := do
  let pool := [call 0,call 1]
  let row : Fin 3 → Row (EffectKey Nat Nat) := fun _ => [familyOccurrence (call 0)]
  let nonePin : Fin 3 → Option (Row (OperationKey Nat Nat Nat)) := fun _ => none
  check "kernel-supported fork passes only after adding a common exact operation"
    (!validateCeiling fork pool (forkPin false) row && validateCeiling fork pool (forkPin true) row)
  check "actual finite reach catalog recovers the expected pointwise greatest rows"
    (let proved := finiteCeiling (flatten fork) pool (forkPin true) row
     proved 0 == [call 0] && proved 1 == [call 0] && proved 2 == pool)
  let pure : Problem 3 := fork ++ [(.var 2,.empty)]
  let correct : Fin 3 → Row (EffectKey Nat Nat) := fun i => if i = 1 then row i else []
  check "pure upper bound eliminates predecessor row without defaulting the independent row"
    (validateCeiling pure pool nonePin correct &&
      !validateCeiling pure pool nonePin row)
  let impossible : Problem 3 := [(.var 0,.join (.var 1) (.var 2))]
  check "unsupported right join is not reclassified as a known feasible solver instance"
    (!validateCeiling impossible pool nonePin (fun _ => []))
  let cycle : Problem 3 := [(.var 0,.var 1),(.var 1,.var 0)]
  let solved := finiteCeiling (flatten cycle) pool nonePin row
  check "a bidirectional flow retains both exact names at both vertices up to row inclusion"
    (validateCeiling cycle pool nonePin row && solved 0 == pool && solved 1 == pool)
