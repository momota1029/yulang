import Yulang.GeneralDeclarativeI65I74SurfaceA2I125UpperReplay643

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open I125Upper643

def bytes (f : String) : IO ByteArray := IO.FS.readBinFile
  ("../notes/design/i125-c643/fixtures/" ++ f ++ ".yu")

def exactSpan (b : ByteArray) (s : Site) (str : String) : Bool :=
  (b.extract s.lo s.hi).data == str.toUTF8.data

def yes (name : String) (q : Nat) (companion : Bool) : IO (UpperReport × UpperWire) := do
  let b ← bytes name
  let some d := readUpperDoc b | throw (IO.userError s!"upper doc did not decode: {name}")
  let some (r,w) := runUpper b q | throw (IO.userError s!"upper replay did not run: {name}")
  unless checkUpper b q r w do
    throw (IO.userError s!"exact upper replay rejected its wire: {name}")
  match r,companion with
  | .field k _, false | .companion k "upperbox" _, true =>
    unless k == q do throw (IO.userError "real call occurrence changed")
  | _,_ => throw (IO.userError s!"wrong tier/owner: {name}")
  unless exactSpan b w.origin "view" && exactSpan b w.requested "view" &&
      exactSpan b w.receiver d.form.receiver && exactSpan b w.actualArg d.ordinary.emit &&
      exactSpan b w.originalUse "prepared" && exactSpan b w.graph.fieldSite "next" &&
      exactSpan b w.graph.recCallSite "loop n" do
    throw (IO.userError s!"original byte positions lost at {name}")
  if checkUpper b q r {w with origin := w.requested} ||
      checkUpper b q r {w with originalUse := ⟨0,0⟩} ||
      checkUpper b (q-1) r w then
    throw (IO.userError s!"forged origin/use/occurrence accepted: {name}")
  IO.println s!"PASS {name}: preserved true upper member, call operands, release use, recursive field and call, forged wire rejected"
  pure (r,w)

def no (name : String) (q : Nat) : IO Unit := do
  let b ← bytes name
  unless (runUpper b q).isNone do throw (IO.userError s!"accepted {name}")
  IO.println s!"PASS {name}: scoped upper replay rejects"

def main : IO Unit := do
  let (field,w) ← yes "upper-field-wins" 16 false
  let _ ← yes "upper-field-skips-role-root-k2" 16 false
  let (comp,v) ← yes "upper-companion-wins" 17 true
  let f ← bytes "upper-field-wins"
  let c ← bytes "upper-companion-wins"
  if checkUpper f 16 comp v || checkUpper c 17 field w then
    throw (IO.userError "borrowed field/companion wires were accepted")
  if checkUpper c 17 (.companion 17 "otherbox" v.origin) v then
    throw (IO.userError "alien reported owner was accepted")
  IO.println "PASS cross-file/cross-tier wire and forged report owner rejected"
  no "upper-alien-owner" 17
  no "upper-private-companion" 17
  no "upper-wrong-constructor-tag" 17
