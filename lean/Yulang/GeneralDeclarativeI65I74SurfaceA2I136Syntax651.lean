import Yulang.GeneralDeclarativeI65I74SurfaceA2I133Goal650

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I136
open I125Upper643

def canonicalPart (s : String) (read : String → Option α) (emit : α → String) : Bool :=
  (read s).any (fun x => emit x == s)

def ReceiverWritten (s : String) : Prop :=
  (∃ a, parseArg s = some a ∧ a.emit = s) ∨
  (∃ a, readField s = some a ∧ a.emit = s) ∨
  (∃ a, readNom s = some a ∧ a.emit = s)

def canonicalReceiver (s : String) : Bool :=
  canonicalPart s parseArg WrittenArg.emit ||
  canonicalPart s readField FieldLit.emit ||
  canonicalPart s readNom NomLit.emit

def writtenLine (binding receiver method : String) (arg : WrittenArg) : String :=
  "my " ++ binding ++ " = (" ++ receiver ++ ")." ++ method ++ " (" ++ arg.emit ++ ")"

/-- A lexical method call, not a successful interpretation of that call. -/
def ConsumerLineWritten (line : String) : Prop :=
  ∃ binding receiver method arg,
    readCallLine line = some (binding,receiver,method,arg) ∧
    writtenLine binding receiver method arg = line ∧ ReceiverWritten receiver

def readsConsumerLine (line : String) : Bool :=
  (readCallLine line).any fun (binding,receiver,method,arg) =>
    writtenLine binding receiver method arg == line && canonicalReceiver receiver

/-- The terminal anchor is derived by the retained original byte pack.
Only the selected half-open byte range of the unique original file is read. -/
def OccurrenceWritten (files : List OriginalFile) (site : FileSite) : Prop :=
  ∃ line, WindowInOriginal files line.toUTF8 site ∧
    String.fromUTF8? line.toUTF8 = some line ∧ ConsumerLineWritten line

def readOccurrence (files : List OriginalFile) (site : FileSite) : Bool :=
  match files.filter (fun f => f.path == site.path) with
  | [f] =>
    if site.lo < site.hi ∧ site.hi ≤ f.bytes.size then
      let bytes := f.bytes.extract site.lo site.hi
      (String.fromUTF8? bytes).any fun line =>
        decide (line.toUTF8 = bytes) && readsConsumerLine line
    else false
  | _ => false

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I136
