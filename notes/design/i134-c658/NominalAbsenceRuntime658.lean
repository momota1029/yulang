import NominalAbsence658

open C658Nominal
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

private def raw := include_str "fixtures/bare-nominal-entry.yu"
private def child := include_str "fixtures/producer-child.yu"
private def q : OriginalOccurrence := ⟨"e.yu",9⟩
private def source (s : String) : List OriginalFile :=
  [⟨"e.yu",s.toUTF8⟩,⟨"h.yu",child.toUTF8⟩]
private def observe (s : String) : Option NominalAbsence := do
  let e ← readEntry (source s) q.path
  let st ← readUpperStatic655 (source s) e q
  let .nominal n := st.terminal.receiver | none
  if st.faults == [] then readNominalAbsence e n st.terminal.parts.method else none
private def isBare : Option NominalAbsence → Bool
  | some (.bare _) => true
  | _ => false
private def otherName : Option NominalAbsence → Option String
  | some (.otherCompanion d) => some d.declaration.method
  | _ => none
private def expect (s : String) (pass : Bool) : IO Unit :=
  if pass then IO.println ("PASS " ++ s) else throw (IO.userError s)

def main : IO Unit := do
  let other := raw.replace "struct Z { w: e }" "struct Z { w: e } with:\n    our z.c u = \"\""
  expect "bare struct and a real differently named companion produce different absence witnesses"
    (isBare (observe raw) && otherName (observe other) == some "c")
  expect "requested companion method is not absent even when the literal field has another name"
    ((observe (other.replace ".v (x)" ".c (x)")).isNone &&
      (runFinalView655 (source other) q).isNone)
  expect "requested nominal field is not absent even when the companion has another name"
    ((observe (other.replace ".v (x)" ".w (x)")).isNone)
  expect "malformed companion and unresolved owner stay outside both forms of certified absence"
    ((observe (raw.replace "struct Z { w: e }" "struct Z { w: e } with:")).isNone &&
      (observe (raw.replace "(Z {" "(Q {")).isNone)
