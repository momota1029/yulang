import CanonicalRows665

open Dots.I134.C664 Dots.I134.C665

def ensure (label : String) (c : Bool) : IO Unit :=
  if c then IO.println ("PASS " ++ label) else throw <| IO.userError label

/-- Deliberately the archived one-line fixture shape only. Does not lower
arbitrary calls, module names, type indices or handler expressions. -/
def literalOperationFamily (s : String) : Option String := do
  let [_, tail] := s.splitOn "\nmy f () = " | none
  let line ← (tail.splitOn "\n").head?
  let [n, "o()"] := line.splitOn "::" | none
  if n.isEmpty then none else some n

def readFixture (p : String) : IO String := do
  let data ← IO.FS.readBinFile p
  let some text := String.fromUTF8? data | throw <| IO.userError "fixture UTF-8"
  let some label := literalOperationFamily text | throw <| IO.userError "fixture literal operation"
  pure label

def main : List String → IO Unit
  | [before,after] => do
    let e ← readFixture before
    let other ← readFixture after
    ensure "the two archive texts independently yield literal operation family E"
      (e == "E" && other == e)
    let l := encoded [e]
    let u := encoded ["F", e, e]
    ensure "closed label inclusion is covariant, not equality or reverse containment"
      (validateInclusion l u && !validateInclusion u l)
    ensure "a lexical case change is not normalization"
      (!validateInclusion l (encoded ["e", "F"]))
    ensure "unused invalid UTF-8 code is not discarded from the upper row"
      (checkInclusion l (l ++ [256]) && !validateInclusion l (l ++ [256]))
    ensure "invalid digit is not silently discarded from the lower row"
      (!validateInclusion (l ++ [257]) u)
    ensure "empty closed row compares below a duplicate-containing closed row"
      (validateInclusion [] u && !validateInclusion u [])
    let a : FamilyAddress := ⟨"first.yu",e⟩
    let b : FamilyAddress := ⟨"second.yu",other⟩
    ensure "same literal name from different synthetic declaring paths differs"
      (a.spelling == b.spelling && addressCode a != addressCode b &&
        decodeAddress (addressCode a) == some a && decodeAddress (addressCode b) == some b)
    ensure "no matching archive call is not treated as a pure result"
      (literalOperationFamily "my f () = E::o()\n" == none)
  | _ => throw <| IO.userError "expected two archived fixture paths"
