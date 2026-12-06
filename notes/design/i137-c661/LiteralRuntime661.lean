import Literal661
import Contrast661

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I137661

private def ensure (label : String) (good : Bool) : IO Unit := do
  unless good do throw (IO.userError label)
  IO.println ("PASS " ++ label)

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "specify fixture directory")
  let read (name : String) := IO.FS.readBinFile (dir ++ "/" ++ name ++ ".yu")
  let entry ← read "entry"
  let opened ← read "open-block-comment"
  let reserved ← read "reserved-argument"
  let spaced ← read "extra-space"
  ensure "actual original bytes equal the public kernel proof input and terminal offsets"
    (entry == I136.auditEntry.bytes &&
      entry.extract 0 1145 == I137Prefix661.originalBefore661.toUTF8 &&
      entry.extract 1145 1202 == I137Terminal661.auditedCallLine661.toUTF8)
  let common := String.intercalate "\n\n" I137Prefix661.oldBodyBlocks661 ++ "\n\n"
  let prod := "my released = [grain::sprout].pack ()"
  let blocked := (common ++ prod ++ " /*\n" ++ I137Terminal661.auditedCallLine661 ++ "\n").toUTF8
  let lineComment := (common ++ prod ++ " //\n" ++ I137Terminal661.auditedCallLine661 ++ "\n").toUTF8
  ensure "exact open-comment fixture instantiates the marker contrast with same total length and terminal window"
    (opened == blocked && blocked.size == lineComment.size &&
      blocked.extract 1148 1205 == lineComment.extract 1148 1205 &&
      I137Prefix661.incomingRoot common.toList)
  ensure "malformed and spaced theorem inputs are the exact two terminal fixture lines"
    (reserved.extract 1145 1197 == "my answer = ({slot: wind released}).render (if else)".toUTF8 &&
      spaced.extract 1145 1203 == "my answer  = ({slot: wind released}).render (cobalt::blue)".toUTF8)

  let winner ← read "winner"
  let spare ← read "1-my-extra"
  let some spareText := String.fromUTF8? spare | throw (IO.userError "expected spare UTF-8")
  let changed := spareText.replace "our x.audit u = \"正しい 🧭\"" "our x.other u = \"正しい 🧭\""
  let bundle : List OriginalFile := [⟨"entry.yu",entry⟩,⟨"winner.yu",winner⟩,⟨"spare.yu",changed.toUTF8⟩]
  let q : OriginalOccurrence := ⟨"entry.yu",21⟩
  let some (.staticRejected [a,b,c]) := runPilot661 bundle q |
    throw (IO.userError "expected one missing signature, then two unexpected methods")
  ensure "real source mutation keeps missing-first and exact declaration order; reversed submission rejected"
    (a.kind == .missing && a.method.name == "audit" &&
      b.kind == .unexpected && b.method.name == "other" &&
      c.kind == .unexpected && c.method.name == "wrong" &&
      [a,b,c].all (fun d => [d.role,d.implementation,d.signature,d.method].all (checksName bundle)) &&
      checkPilot661 bundle q (.staticRejected [a,b,c]) &&
      !checkPilot661 bundle q (.staticRejected [c,b,a]))
