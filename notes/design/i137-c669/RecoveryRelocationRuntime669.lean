import RecoveryRelocation669
open I137Observer662 Dots.I137.C669 Dots.I137.C666.RootOrdinal

def check (text : String) (b : Bool) : IO Unit :=
  if b then IO.println s!"PASS {text}" else throw (IO.userError text)

def main : IO Unit := do
  let window : Span := ⟨11,21⟩
  let bytes := 5
  let nodes := 2
  let rank := 4
  let mapped := offsetSpan bytes window
  let r := rank + nodes
  let ownerOffWindow : Recovery := ⟨some rank,⟨34,36⟩⟩
  let prev : Recovery := ⟨some 1,⟨12,16⟩⟩
  let point : Recovery := ⟨none,⟨16,16⟩⟩
  let last : Recovery := ⟨none,⟨21,21⟩⟩
  let fresh := fun p a => recoverySafe (combineRecovery bytes nodes p a) mapped r
  check "positive-width older recovery just touching the left endpoint is disjoint"
    (fresh (some [prev]) (some []))
  check "foreign zero-width recovery at the same endpoint cannot be discarded"
    (!fresh (some [point]) (some []))
  check "relocating both axes preserves same-owner veto arbitrarily far from the call"
    (!fresh (some [prev]) (some [ownerOffWindow]) &&
      recoverySafe (some [{ownerOffWindow with extent := offsetSpan bytes ownerOffWindow.extent}]) mapped r)
  check "EOF-width zero recovery remains on the new closed boundary"
    (!fresh (some []) (some [last]) &&
      recoverySafe (some [⟨none,⟨27,28⟩⟩]) mapped r)
  check "unknown prefix and unknown suffix are each still unknown"
    (!fresh none (some []) && !fresh (some [prev]) none)
  check "disjoint known prefix plus known safe suffix preserves the original verdict"
    (fresh (some [prev,⟨none,⟨0,2⟩⟩]) (some [⟨none,⟨0,2⟩⟩]))
  let pre : List RootChild := [.token,.node false,.token,.node false]
  let suffix : List RootChild := [.token,.node false,.node true]
  check "raw direct-child index and node-only ordinal move by two different prefix counts"
    (select suffix == some (2,1) && select (pre++suffix) == some (6,3))
  check "combined chosen coordinates require both known projections and exclude boundary touch"
    (selectAndRecover (pre++suffix) (combineRecovery bytes nodes (some [prev]) (some [])) mapped ==
       some (6,3) &&
     (selectAndRecover (pre++suffix) (combineRecovery bytes nodes (some [point]) (some [])) mapped).isNone)
  check "an additional marked root child invalidates uniqueness before any recovery narrowing"
    ((selectAndRecover (.node true::(pre++suffix)) (some []) mapped).isNone)
