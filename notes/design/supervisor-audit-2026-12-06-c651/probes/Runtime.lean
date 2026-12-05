import Audit.I136C651Literal
import Yulang.GeneralDeclarativeI65I74SurfaceA2I136Inert651

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I136

private def require (label : String) (ok : Bool) : IO Unit := do
  unless ok do
    throw (IO.userError label)
  IO.println ("PASS " ++ label)

private def load (dir name path : String) : IO OriginalFile :=
  return ⟨path, ← IO.FS.readBinFile (dir ++ "/" ++ name ++ ".yu")⟩

private def callLine := "my answer = ({slot: wind released}).render (cobalt::blue)"
private def producerLine := "my released = [grain::sprout].pack ()"
private def site : OriginalOccurrence := ⟨"entry.yu", 21⟩
private def fault : MethodFault :=
  ⟨.unexpected, ⟨"AuditOne", ⟨"entry.yu", 14, 751, 759⟩⟩,
    ⟨"AuditOne", ⟨"spare.yu", 1, 67, 75⟩⟩, ⟨"audit", ⟨"entry.yu", 14, 774, 779⟩⟩,
    ⟨"wrong", ⟨"spare.yu", 1, 131, 136⟩⟩⟩
private def packet := Pilot650.staticRejected [fault]

private def sameFile (a b : OriginalFile) : Bool :=
  a.path == b.path && a.bytes == b.bytes

private def exactWindow (files : List OriginalFile) (token : NameWindow) : Bool :=
  match files.filter (fun file => file.path == token.site.path) with
  | [file] => file.bytes.extract token.site.lo token.site.hi == token.name.toUTF8
  | _ => false

private def windowReads (files : List OriginalFile) (entry : OriginalFile)
    (lo hi : Nat) (line : String) : Bool :=
  (lexicalPack files site).any fun p =>
    p.call == ⟨entry.path, site.row, lo, hi⟩ &&
    entry.bytes.extract lo hi == line.toUTF8 && readOccurrence files p.call

private def rejects (files : List OriginalFile) (q : OriginalOccurrence) : Bool :=
  (runPilot651 files q).isNone && !checkPilot651 files q packet

private def diagnoses (files : List OriginalFile) : Bool :=
  runPilot651 files site == some packet && checkPilot651 files site packet

/-- Check the exact C650 originals and the named C651 byte mutations through
the pilot and its result checker. Report both matches and counterexamples. -/
def main (args : List String) : IO Unit := do
  let [previous, fixtures] := args | throw (IO.userError "expected C650 and C651 fixture directories")
  let entry ← load previous "entry" "entry.yu"
  let winner ← load previous "winner" "winner.yu"
  let spare ← load previous "1-my-extra" "spare.yu"
  let cleanSpare ← load previous "clean" "spare.yu"
  let files := [entry, winner, spare]
  let clean := [entry, winner, cleanSpare]
  let some text := String.fromUTF8? entry.bytes | throw (IO.userError "invalid baseline UTF-8")
  let mutation (name old new : String) : IO OriginalFile := do
    let changed ← load fixtures name "entry.yu"
    unless entry.bytes != changed.bytes && changed.bytes == (text.replace old new).toUTF8 do
      throw (IO.userError ("fixture differs beyond specified mutation: " ++ name))
    return changed

  require "typed application embeds exactly the three independent C650 originals"
    (files.length == auditFiles651.length &&
      List.zipWith sameFile files auditFiles651 == [true, true, true] &&
      auditSite651 == site && auditFault651 == fault)
  require "real occurrence and exact old diagnostic, all four original token windows"
    (windowReads files entry 1145 1202 callLine &&
      runPilot650 files site == some packet && diagnoses files &&
      [fault.role, fault.implementation, fault.signature, fault.method].all (exactWindow files))
  require "same membership with a duplicate still fails the exact executable packet"
    (!checkPilot651 files site (.staticRejected [fault, fault]))

  let noCall ← mutation "no-call" callLine "my answer = true"
  let noCallFiles := [noCall, winner, spare]
  require "C650 accepts the stale packet on original no-call bytes"
    (runPilot650 noCallFiles site == some packet && checkPilot650 noCallFiles site packet)
  require "C651 rejects the no-call result and packet despite the same static fault"
    ((lexicalPack noCallFiles site).isSome &&
      readMethodFaults noCallFiles site == some [fault] && rejects noCallFiles site)
  require "ordinal one before the occurrence fails"
    (rejects files ⟨site.path, site.row - 1⟩)
  require "ordinal one past the occurrence fails"
    (rejects files ⟨site.path, site.row + 1⟩)
  require "loaded child path at the same ordinal fails"
    (rejects files ⟨"winner.yu", site.row⟩)

  let unselectable ← mutation "unselectable" callLine
    "my answer = ({slot: wind released}).auditImpossible (cobalt::blue)"
  require "real call with no matching method still gives the exact loaded diagnostic"
    ((runPilot648 [unselectable, winner, cleanSpare] site).isNone &&
      diagnoses [unselectable, winner, spare])

  let commented ← mutation "line-comment" callLine ("// " ++ callLine)
  let commentedFiles := [commented, winner, spare]
  require "line-comment lookalike fails despite a successful old scan"
    (readMethodFaults commentedFiles site == some [fault] && rejects commentedFiles site)
  let utf8 ← mutation "utf8-prefix" "二項 🦊" "二項 🦊雪"
  let utf8Files := [utf8, winner, spare]
  require "three extra UTF-8 bytes before the unchanged call move both window endpoints by three"
    (windowReads utf8Files utf8 1148 1205 callLine && diagnoses utf8Files)

  let openComment ← mutation "open-block-comment" producerLine (producerLine ++ " /*")
  let openFiles := [openComment, winner, spare]
  require "counterexample: the scanner accepts the call text after an unmatched block-comment opener"
    (windowReads openFiles openComment 1148 1205 callLine && diagnoses openFiles)
  let invalidArg ← mutation "reserved-argument" callLine
    "my answer = ({slot: wind released}).render (if else)"
  require "counterexample: the scanner accepts the reserved words if else as an ordinary argument"
    (diagnoses [invalidArg, winner, spare])
  let extraSpace ← mutation "extra-space" callLine
    "my answer  = ({slot: wind released}).render (cobalt::blue)"
  let spacedFiles := [extraSpace, winner, spare]
  require "canonical spacing limit: a second space before = keeps the scan but loses the diagnostic"
    (readMethodFaults spacedFiles site == some [fault] && rejects spacedFiles site)

  let some (.resolved answer) := runPilot650 clean site |
    throw (IO.userError "C650 clean baseline did not resolve")
  require "clean input preserves the complete resolved answer, trace and wire"
    (runPilot651 clean site == some (.resolved answer) && checkPilot651 clean site (.resolved answer))

  let bystander : OriginalFile := ⟨"unloaded.yu", "my bystander = true\n".toUTF8⟩
  let garbage := ByteArray.mk #[255, 254, 192, 10]
  let badWithBystander := files ++ [bystander]
  let cleanWithBystander := clean ++ [bystander]
  let changedBad := replacePayload badWithBystander bystander.path garbage
  let changedClean := replacePayload cleanWithBystander bystander.path garbage
  require "replacement corrupts an existing unloaded file without changing its path"
    (bystander.bytes != garbage && changedBad.map (·.path) == badWithBystander.map (·.path) &&
      (changedBad.getLast?).any (fun f => f.bytes == garbage))
  require "unloaded replacement preserves a nonempty diagnostic and a resolved result"
    (diagnoses badWithBystander && diagnoses changedBad &&
      runPilot651 cleanWithBystander site == some (.resolved answer) &&
      runPilot651 changedClean site == some (.resolved answer))
