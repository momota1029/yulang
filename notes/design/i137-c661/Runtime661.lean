import Yulang.I137C661Source
import Audit.I136C651Literal

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I137661

private def ensure (msg : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError msg)
  IO.println ("PASS " ++ msg)

private def load (dir name path : String) : IO OriginalFile :=
  return ⟨path, ← IO.FS.readBinFile (dir ++ "/" ++ name ++ ".yu")⟩

private def q : OriginalOccurrence := ⟨"entry.yu",21⟩
private def expected : MethodFault :=
  ⟨.unexpected, ⟨"AuditOne", ⟨"entry.yu",14,751,759⟩⟩,
    ⟨"AuditOne", ⟨"spare.yu",1,67,75⟩⟩,
    ⟨"audit", ⟨"entry.yu",14,774,779⟩⟩, ⟨"wrong", ⟨"spare.yu",1,131,136⟩⟩⟩
private def packet : Pilot650 := .staticRejected [expected]

private def diagnoses (files : List OriginalFile) : Bool :=
  runPilot661 files q == some packet && checkPilot661 files q packet

private def rejects (files : List OriginalFile) (site : OriginalOccurrence) : Bool :=
  (runPilot661 files site).isNone && !checkPilot661 files site packet

private def addresses (files : List OriginalFile) (l h : Nat) (text : String) : Bool :=
  (lexicalPack files q).any (fun p =>
    p.call == ⟨q.path,q.row,l,h⟩ ∧
      (sourceSlices files p.call).any (fun (_,line) => line == text))

private def callLine := "my answer = ({slot: wind released}).render (cobalt::blue)"
private def producer := "my released = [grain::sprout].pack ()"

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "specify the exact fixture directory")
  let entry ← load dir "entry" q.path
  let spare ← load dir "1-my-extra" "spare.yu"
  let winner ← load dir "winner" "winner.yu"
  let cleanSpare ← load dir "clean" "spare.yu"
  let full (e : OriginalFile) := [e,winner,spare]
  let originals := full entry
  let clean := [entry,winner,cleanSpare]
  let fixture (name : String) : IO (List OriginalFile) := do
    let e ← load dir name q.path
    pure (full e)
  let some source := String.fromUTF8? entry.bytes | throw (IO.userError "expected UTF-8")
  let variant (old new : String) := full ⟨q.path,(source.replace old new).toUTF8⟩

  ensure "original: exact authored window, diagnosis, four original token windows"
    (addresses originals 1145 1202 callLine && diagnoses originals &&
      [expected.role,expected.implementation,expected.signature,expected.method].all
        (checksName originals))
  ensure "original aligns with exact C651 packet, not a same-membership duplicate"
    (I136.runPilot651 originals q == some packet &&
      !checkPilot661 originals q (.staticRejected [expected,expected]))
  ensure "wrong ordinals and wrong original path do not alias the operation"
    (rejects originals ⟨q.path,20⟩ && rejects originals ⟨q.path,22⟩ &&
      rejects originals ⟨"winner.yu",21⟩)

  let noCall ← fixture "no-call"
  let commented ← fixture "line-comment"
  let nestedOpen ← fixture "open-block-comment"
  let reserved ← fixture "reserved-argument"
  let spaced ← fixture "extra-space"
  let nonSelectable ← fixture "unselectable"
  let utf ← fixture "utf8-prefix"

  ensure "no call and line-comment cases reject despite the same old static packet"
    ([noCall,commented].all (fun fs =>
      runPilot650 fs q == some packet && rejects fs q))
  ensure "preceding unmatched block comment rejects unchanged 57-byte call, old C651 accepted"
    (addresses nestedOpen 1148 1205 callLine &&
      I136.runPilot651 nestedOpen q == some packet && rejects nestedOpen q)
  ensure "if else is not an ordinary argument; old accepted both run and submitted packet"
    (I136.runPilot651 reserved q == some packet &&
      I136.checkPilot651 reserved q packet && rejects reserved q)
  ensure "extra horizontal space is admitted, with unmodified published packet and shifted original endpoint"
    (addresses spaced 1145 1203
      "my answer  = ({slot: wind released}).render (cobalt::blue)" &&
      (I136.runPilot651 spaced q).isNone && diagnoses spaced)
  ensure "unselectable method gives the static diagnosis without a candidate"
    (diagnoses nonSelectable)
  ensure "three physical UTF-8 bytes shift both endpoints, not the referenced diagnostics"
    (addresses utf 1148 1205 callLine && diagnoses utf)

  let lineMarker := variant producer (producer ++ " //")
  let closedBlocks := variant producer (producer ++ " /*outer /*inner*/ tail*/")
  let openOuter := variant producer (producer ++ " /*outer /*inner*/ tail")
  let openGroup := variant producer (producer ++ " (")
  let plainString := variant "二項 🦊" "二項 🦊 /*"
  let hiddenQuote := variant producer (producer ++ " /* this quote is inert: \" */")
  ensure "same length, offset and terminal bytes as open comment, but preceding line comment ends"
    (addresses lineMarker 1148 1205 callLine && diagnoses lineMarker)
  ensure "balanced nested comments admit; remaining outer comment rejects"
    (diagnoses closedBlocks && runPilot650 openOuter q == some packet && rejects openOuter q)
  ensure "earlier unterminated delimiter does not borrow root position"
    (runPilot650 openGroup q == some packet && rejects openGroup q)
  ensure "plain string hides slash-star; block comment hides quote"
    (diagnoses plainString && diagnoses hiddenQuote)

  let some (.resolved a) := I136.runPilot651 clean q |
    throw (IO.userError "expected clean baseline with complete prior answer")
  ensure "complete resolved answer, source trace and old wire remain unchanged"
    (runPilot661 clean q == some (.resolved a) && checkPilot661 clean q (.resolved a))
  let bystander : OriginalFile := ⟨"unloaded.yu", "my bystander = true\n".toUTF8⟩
  let garbage := ByteArray.mk #[255, 254, 192, 10]
  ensure "replacement of existing unloaded bytes preserves both exact routes"
    (diagnoses (originals ++ [bystander]) &&
      diagnoses (replacePayload (originals ++ [bystander]) bystander.path garbage) &&
      runPilot661 (replacePayload (clean ++ [bystander]) bystander.path garbage) q ==
        some (.resolved a))

  for (name, which) in [("field-entry","winner"),("companion-entry","companion-winner")] do
    let upper ← load dir name "entry.yu"
    let other ← load dir which "winner.yu"
    let upperRow := (((String.fromUTF8? upper.bytes).getD "").splitOn "\n\n").length
    let upperQ : OriginalOccurrence := ⟨"entry.yu",upperRow⟩
    let upperAudit := [upper,other,spare]
    let upperClean := [upper,other,cleanSpare]
    ensure (name ++ ": inherited upper source, exact diagnosis and clean route")
      (match I136.runPilot651 upperAudit upperQ, I136.runPilot651 upperClean upperQ with
      | some (.staticRejected fs), some (.resolved a) =>
        runPilot661 upperAudit upperQ == some (.staticRejected fs) &&
          checkPilot661 upperAudit upperQ (.staticRejected fs) &&
          runPilot661 upperClean upperQ == some (.resolved a)
      | _,_ => false)

  ensure "other inherited terminal receiver forms use real one-call token structure"
    (["my v = (cobalt::blue).go (wind released)",
      "my v = ([wind released]).go ({slot: wind released})",
      "my v = ({method: \\x -> \"(.)\"}).go (cobalt::blue)",
      "my v = (item { slot: cobalt::blue }).go (cobalt::blue)"].all I137Terminal661.readLine)
  ensure "two unrelated nodes or unfilled structures do not constitute one call"
    (!I137Terminal661.readLine "my v = (cobalt::blue).go; (wind released)" &&
      !I137Terminal661.readLine "my v = (cobalt::blue).go (wind)" &&
      !I137Terminal661.readLine "my v = (cobalt::blue).go (if else)" &&
      !I137Terminal661.readLine "my v = (cobalt::blue).go (wind released )")
  ensure "unsupported source modes fail closed instead of lending root state"
    (!I137Prefix661.incomingRoot "---\nmy example = 1\n".toList &&
      !I137Prefix661.incomingRoot "my x = \"%{y}\"\n".toList &&
      !I137Prefix661.incomingRoot "my x = \"\"\"long\"\"\"\n".toList)

  IO.println "C661 scoped guard runtime PASS"
