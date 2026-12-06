import Visibility672
open Dots.I134.C672.Visibility Dots.I134.C671 Dots.I137.C669

def must (label : String) (pass : Bool) : IO Unit := do
  if !pass then throw (IO.userError label)
  IO.println s!"PASS {label}"

def getBytes (file : System.FilePath) : IO Bytes := do
  return (← IO.FS.readBinFile file).data.toList

def main (args : List String) : IO Unit := do
  let [dir'] := args | throw (IO.userError "expected fixtures")
  let d := System.FilePath.mk dir'
  let ordinary ← getBytes (d/"flip-act.yu")
  let pubFile ← getBytes (d/"flip-pub-act.yu")
  let n : PlainAct := ⟨"flip".toUTF8.data.toList,"coin".toUTF8.data.toList⟩
  must "same qualified names, authentically distinct written modifiers"
    (readMarked ordinary == some (.our,n) && readMarked pubFile == some (.pub,n))
  let private' := "act flip:\n    my coin: () -> bool\n".toUTF8.data.toList
  must "my is outside the operation signature fragment" ((readMarked private').isNone)
  must "canonical public spelling retains original byte intervals for modifier and both names"
    (originalSlice pubFile ⟨14,17⟩ == "pub".toUTF8.data.toList &&
     originalSlice pubFile ⟨4,8⟩ == n.family &&
     originalSlice pubFile ⟨18,22⟩ == n.operation)
  must "same length gives the same operation byte window but cannot change the retained modifier"
    (originalSlice ordinary ⟨18,22⟩ ==
      originalSlice pubFile ⟨18,22⟩ && readMarked ordinary != readMarked pubFile)
  must "an uppercase lookalike tag is not a normalized alias"
    ((readMarked "act flip:\n    Pub coin: () -> bool\n".toUTF8.data.toList).isNone)
  must "the older reader remains exact for its scope rather than silently widening"
    (readAct ordinary == some n && (readAct pubFile).isNone)
