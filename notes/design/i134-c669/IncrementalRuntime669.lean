import IncrementalFlat669
open Dots.I134.C669 Dots.I134.C668 Dots.I134.C667 Yulang.Effects Yulang.RowFlowSchemes

def check (text : String) (ok : Bool) : IO Unit :=
  if ok then IO.println s!"PASS {text}" else throw (IO.userError text)

abbrev V := Fin 3
abbrev O := OperationKey Nat Nat Nat
abbrev E := EffectKey Nat Nat

def graph : Problem 3 := [(.var 0,.var 1),(.var 0,.var 2)]
def showRow : V → Row E := fun _ => [familyOccurrence (call 0)]
def oldPins (i : V) : Option (Row O) :=
  if i = 1 then some [call 0] else none

def main : IO Unit := do
  let palette := [call 0,call 1]
  let flat := flatten graph
  let before := finiteCeiling flat palette oldPins showRow
  check "old anchored fork with one open endpoint has a valid greatest row assignment"
    (validateCeiling graph palette oldPins showRow &&
      before 0 == [call 0] && before 1 == [call 0] && before 2 == palette)
  let good := incrementalFlat flat before 2 [call 0,call 1]
  check "compatible insertion only intersects predecessors and changes no unaffected row"
    (validateLocalUpdate graph before oldPins showRow 2 [call 0,call 1] &&
      good 0 == [call 0] && good 1 == before 1 && good 2 == palette)
  let bad := incrementalFlat flat before 2 [call 1]
  check "same displayed family at both exact sinks cannot rescue lost shared predecessor under insertion"
    (!validateLocalUpdate graph before oldPins showRow 2 [call 1] &&
      bad 0 == [] && bad 1 == [call 0] && bad 2 == [call 1])
  check "conditioned local validation and full recomputation agree on the rejected fork"
    (validateLocalUpdate graph before oldPins showRow 2 [call 1] ==
      validateCeiling graph palette (addAnchor oldPins 2 [call 1]) showRow)
  check "a key outside the finite exact palette remains forbidden despite matching visible family"
    (!validateLocalUpdate graph before oldPins showRow 2 [call 0,call 9] &&
      familyOccurrence (call 9) == familyOccurrence (call 0))
  let chain : Problem 3 := [(.var 0,.var 2)]
  let leftPin : V → Option (Row O) := fun i => if i = 0 then some [call 0] else none
  let b := finiteCeiling (flatten chain) palette leftPin showRow
  check "fixed earlier exact row blocks a later anchor with a compatible family but different operation"
    (validateCeiling chain palette leftPin showRow &&
      !validateLocalUpdate chain b leftPin showRow 2 [call 1])
  let cycle : Problem 3 := [(.var 0,.var 1),(.var 1,.var 0)]
  let unset : V → Option (Row O) := fun _ => none
  let c := finiteCeiling (flatten cycle) palette unset showRow
  let t := incrementalFlat (flatten cycle) c 0 [call 1]
  check "cycle insertion filters both reachable vertices but not the unrelated one"
    (validateLocalUpdate cycle c unset showRow 0 [call 1] &&
       t 0 == [call 1] && t 1 == [call 1] && t 2 == palette)
