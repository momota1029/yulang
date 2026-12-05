import NominalBareGap658

open C658Bare
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

private def raw := include_str "fixtures/bare-nominal-entry.yu"
private def child := include_str "fixtures/producer-child.yu"
private def q : OriginalOccurrence := ⟨"e.yu",9⟩
private def src (s : String) : List OriginalFile :=
  [⟨"e.yu",s.toUTF8⟩,⟨"h.yu",child.toUTF8⟩]
private def req (s : String) (pass : Bool) : IO Unit :=
  if pass then IO.println ("PASS " ++ s) else throw (IO.userError s)

def main : IO Unit := do
  let input := src raw
  let some bare := readBareGap input q | throw (IO.userError "no authenticated bare owner")
  req "one-line bare owner and enum have exact original positions, and old upper has no result"
    (bare.owner.origin == ⟨"e.yu",2,20,37⟩ &&
      bare.enumeration.origin == ⟨"e.yu",1,8,18⟩ && (runFinalView655 input q).isNone)
  req "the nominal field with the requested name is not missing every upper member"
    ((readBareGap (src (raw.replace ".v (x)" ".w (x)")) q).isNone)
  req "no such owner is not a certified bare owner"
    ((readBareGap (src (raw.replace "(Z {" "(Q {")) q).isNone)
  req "an actual different companion is not a bare struct"
    ((readBareGap (src (raw.replace "struct Z { w: e }"
      "struct Z { w: e } with:\n    our z.c u = \"\"")) q).isNone)
  req "a malformed companion is not a bare struct either"
    ((readBareGap (src (raw.replace "struct Z { w: e }"
      "struct Z { w: e } with:")) q).isNone)
  req "two declarations of the same owner are not evidence of an unambiguous bare struct"
    ((readBareGap (src (raw.replace "struct Z { w: e }"
      "struct Z { w: e }\n\nstruct Z { w: e }")) ⟨"e.yu",10⟩).isNone)
  req "a different constructor tag is not covered by the certified singleton enum"
    ((readBareGap (src (raw.replace "e::t" "e::u")) q).isNone)
  req "the preceding non-call line cannot substitute for the terminal occurrence"
    ((readBareGap input ⟨"e.yu",8⟩).isNone)
