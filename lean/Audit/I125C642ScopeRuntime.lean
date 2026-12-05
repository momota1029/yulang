import Yulang.GeneralDeclarativeI65I74SurfaceA2I125ScopeProbe642

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125ScopeProbe642

private def expect (caption : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ caption) else throw (IO.userError ("FAIL " ++ caption))

private def loadProbe (name : String) (source : Source2) :
    IO (ByteArray × Source2 × Report635 × Wire635) := do
  let bytes ← IO.FS.readBinFile ("../notes/design/i125-c642/fixtures/" ++ name ++ ".yu")
  let some f := decodeTrial bytes | throw (IO.userError (name ++ " cannot decode"))
  let some (r,w) := run635 f f.consumerRow | throw (IO.userError (name ++ " cannot replay"))
  expect (name ++ ": literal bytes, decoder, whole I-126 record and declared source agree")
    (decide (bytes = source.emit.toUTF8) && decide (f = source) &&
      check635 bytes f.consumerRow r w)
  expect (name ++ ": scoped per-role observation agrees with the physical byte replay")
    (readFacts bytes f.consumerRow == some (authoredFacts source))
  return (bytes, f, r, w)

def main : IO Unit := do
  let (b1,f1,r1,w1) ← loadProbe "one-impl-two-role-names" singleMatch
  let (b2,f2,r2,w2) ← loadProbe "one-role-k2-other-role-safe" interRoleCycle
  let (b3,f3,_,_) ← loadProbe "same-role-k2-reordered" interRoleCycleSwapped
  let (b4,f4,r4,w4) ← loadProbe "two-roles-both-safe" bothSafe
  expect "report and wire borrowed from the safe fixture are rejected at the cycling bytes"
    (!check635 b2 f2.consumerRow r4 w4)
  expect "producer, rather than consumer, occurrence has no role facts"
    ((readFacts b2 f2.producerRow).isNone)
  expect "I-126 old pooled election differs across one-match, cycling and safe controls"
    (r1.election == some (.kept 13) && r2.election == some .rejectedK2 &&
      r4.election == some .ambiguous)
  let Some1 := readFacts b1 f1.consumerRow
  let Some2 := readFacts b2 f2.consumerRow
  let Some3 := readFacts b3 f3.consumerRow
  let Some4 := readFacts b4 f4.consumerRow
  expect "only Visit reaches K2 among two eligible roles, with no root K2"
    (Some2 == some ([⟨"Visit",[13],[13]⟩,⟨"Guest",[14],[]⟩],[]))
  expect "row permutation moves the K2 row but keeps the offending role"
    (Some3 == some ([⟨"Guest",[13],[]⟩,⟨"Visit",[14],[14]⟩],[]))
  expect "same name with no impl differs from a safe second eligible role"
    (Some1 == some ([⟨"Visit",[13],[]⟩,⟨"Guest",[],[]⟩],[]) &&
      Some4 == some ([⟨"Visit",[13],[]⟩,⟨"Guest",[14],[]⟩],[]))
  let swappedOrigin := {w2 with visits := w2.visits.map fun s =>
    if s.owner == 13 then {s with roleRow := 12} else s}
  expect "forged role origin still fails the whole-byte gate"
    (!check635 b2 f2.consumerRow r2 swappedOrigin &&
      !check635 b1 f1.consumerRow r1 w2 &&
      check635 b1 f1.consumerRow r1 w1)
