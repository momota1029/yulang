import Yulang.GeneralDeclarativeI65I74SurfaceA2I131Goal648

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125Upper643

def readLayoutFile (dir name path : String) : IO OriginalFile := do
  return ⟨path,← IO.FS.readBinFile (dir ++ "/" ++ name ++ ".yu")⟩

def appendBlank (f : OriginalFile) (count : Nat) : OriginalFile :=
  {f with bytes := f.bytes ++ (String.ofList (List.replicate count '\n')).toUTF8}

def textWith (f : OriginalFile) (fromWord toWord : String) : OriginalFile :=
  {f with bytes := ((String.fromUTF8? f.bytes).getD "").replace fromWord toWord |>.toUTF8}

/-- This samples literal layout cases only. The expected invariant is
that the independent one-file checker and new declaration packaging
cannot both succeed while the exact original trace fails to exist. -/
def main (args : List String) : IO Unit := do
  let d := args.headD "../notes/design/i131-c648/fixtures"
  let safe ← readLayoutFile d "safe-our" "safe.yu"
  let second ← readLayoutFile d "second" "second.yu"
  let looping ← readLayoutFile d "looping" "looping.yu"
  let reached ← readLayoutFile d "reached" "reached.yu"
  let released ← readLayoutFile d "released" "released.yu"
  let entrySafe ← readLayoutFile d "entry-safe" "entry.yu"
  let entryBoth ← readLayoutFile d "entry-both" "entry.yu"
  let entryK2 ← readLayoutFile d "entry-k2" "entry.yu"
  let entryReached ← readLayoutFile d "entry-reached" "entry.yu"
  let entryWhere ← readLayoutFile d "entry-where" "entry.yu"
  let entryUpper ← readLayoutFile d "entry-upper-field" "entry.yu"
  let entryCompanion ← readLayoutFile d "entry-upper-companion" "entry.yu"
  let entryCollision ← readLayoutFile d "entry-upper-collision" "entry.yu"
  let mut total := 0
  let mut prepared := 0
  let mut baseAccept := 0
  for (entry,k) in [(entrySafe,16),(entryBoth,17),(entryK2,17),(entryReached,16),
      (entryWhere,16),(entryUpper,17),(entryCompanion,18),(entryCollision,18)] do
    for override in ["our", "my", "pub"] do
      for body in ["plain", "𠮷 é 🦊", "より長い 語句", "x"] do
        for blank in [0,1,2] do
          let s := appendBlank (textWith (textWith safe "our impl" (override ++ " impl"))
            "別ファイル UTF-8 🦊" body) blank
          let q : OriginalOccurrence := ⟨"entry.yu",k⟩
          let files := [entry,s,second,looping,reached,released]
          total := total+1
          if let some p := prepareEntry648 files q then
            prepared := prepared+1
            if let some (r,w) := runKnown646 p.emit.toUTF8 p.blocks.length then
              baseAccept := baseAccept+1
              let some out := traceOutput files p r w |
                throw (IO.userError s!"original trace missing: case {total} {override} {blank}")
              unless checkPilot648 files q out do
                throw (IO.userError s!"trace not accepted: case {total}")
  IO.println s!"PASS {total} layout samples; {prepared} prepared; {baseAccept} semantic accepts with original trace"
