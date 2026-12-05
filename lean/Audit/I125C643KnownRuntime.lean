import Yulang.GeneralDeclarativeI65I74SurfaceA2I125KnownProof643

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open I125Upper643

def input (name : String) : IO ByteArray :=
  IO.FS.readBinFile ("../notes/design/i125-c643/fixtures/" ++ name ++ ".yu")

/-- The theorem is used at each actual original passed to this IO boundary.
The Boolean on those unchanged bytes is computed by the ordinary Lean
evaluator; the two implication terms are independently kernel checked. -/
theorem apply_fixed_at_case (bs : ByteArray) (q : Nat) (c : MethodReport) (w : MethodWire)
    (ok : checkKnown643 bs q c w = true) :
    ∃ src, ScopedMethodWritten643 bs q src ∧ MethodAnswerWritten643 bs q src c w ∧
      ∃ c' w', MethodAnswerWritten643 bs q src c' w' ∧ checkKnown643 bs q c' w' = true := by
  obtain ⟨src,pre,ans⟩ := (scoped_known_method_priority_holds643 bs q).2 c w ok
  exact ⟨src,pre,ans,(scoped_known_method_priority_holds643 bs q).1 src pre⟩

def verify (name : String) (q : Nat) : IO (ByteArray × MethodReport × MethodWire) := do
  let bs ← input name
  let some (c,w) := runKnown643 bs q | throw (IO.userError s!"no result for {name}")
  if h : checkKnown643 bs q c w = true then
    let _verified := apply_fixed_at_case bs q c w h
    if checkKnown643 bs (q-1) c w then throw (IO.userError "wrong occurrence accepted")
    return (bs,c,w)
  else
    throw (IO.userError s!"failed exact byte check {name}")

def upper (name : String) (q : Nat) (wantCompanion : Bool) : IO (MethodReport × MethodWire) := do
  let (bs,c,w) ← verify name q
  match c,w with
  | .first r,.first v =>
    match r with
    | .field .. => if wantCompanion then throw (IO.userError "wrong field route")
    | .companion _ owner _ =>
      if !wantCompanion || owner != "upperbox" then throw (IO.userError "wrong owner")
    unless (bs.extract v.origin.lo v.origin.hi).data == "view".toUTF8.data &&
        (bs.extract v.originalUse.lo v.originalUse.hi).data == "prepared".toUTF8.data do
      throw (IO.userError "lost original bytes")
    if checkKnown643 bs q c (.first {v with origin := v.requested}) ||
      checkKnown643 bs q c (.first {v with originalUse := ⟨0,0⟩}) then
      throw (IO.userError "counterfeit upper origin was accepted")
    IO.println s!"PASS {name}: fixed relation applied to exact first-stage bytes and wire; origin/use and wrong occurrence mutations rejected"
  | _,_ => throw (IO.userError "role fallback on upper form")
  return (c,w)

def role (name : String) (q : Nat) (want : Option I124.Result) : IO (MethodReport × MethodWire) := do
  let (bs,c,w) ← verify name q
  match c,w with
  | .second r,.second pw =>
    unless r.election == want do throw (IO.userError s!"wrong role election {name}")
    let fake := if want == some .ambiguous then some (.kept 13) else some .ambiguous
    if checkKnown643 bs q (.second {r with election := fake}) w ||
      checkKnown643 bs q c (.second {pw with inputs := []}) ||
      (!pw.visits.isEmpty && checkKnown643 bs q c (.second {pw with visits := []})) ||
      (want == some .rejectedK2 && checkKnown643 bs q
        (.second {r with election := some (.kept 14)}) w) then
      throw (IO.userError "forged decision, bogus physical input or absent inspection path accepted")
    IO.println s!"PASS {name}: fixed relation applied to exact role-stage bytes and wire, result {repr want}; fake election and input tape rejected"
  | _,_ => throw (IO.userError "upper fallback on role form")
  return (c,w)

def no (name : String) (q : Nat) : IO Unit := do
  let bs ← input name
  if (runKnown643 bs q).isSome then throw (IO.userError s!"unexpected result for {name}")
  IO.println s!"PASS {name}: outside the scoped dispatch relation"

def main : IO Unit := do
  let (uc,uw) ← upper "upper-field-wins" 16 false
  let _ ← upper "upper-field-skips-role-root-k2" 16 false
  let _ ← upper "upper-companion-wins" 17 true
  let (rc,rw) ← role "one-impl-two-role-names" 16 (some (.kept 13))
  let _ ← role "one-role-k2-other-role-safe" 17 (some .rejectedK2)
  let _ ← role "same-role-k2-reordered" 17 (some .rejectedK2)
  let _ ← role "two-roles-both-safe" 17 (some .ambiguous)
  let _ ← role "two-roles-both-safe-reordered" 17 (some .ambiguous)
  let _ ← role "role-no-applicable-impl" 16 none
  let ub ← input "upper-field-wins"
  let rb ← input "one-impl-two-role-names"
  if checkKnown643 ub 16 rc rw || checkKnown643 rb 16 uc uw ||
      checkKnown643 ub 16 uc rw || checkKnown643 rb 16 rc uw then
    throw (IO.userError "foreign or mixed-tier report and wire accepted")
  IO.println "PASS borrowing upper/role results or mixing their wires fails in both directions"
  no "upper-alien-owner" 17
  no "upper-private-companion" 17
  no "upper-wrong-constructor-tag" 17
  no "upper-duplicate-nominal-owner" 19
  no "old-field-not-callable" 16
