import LoadedOperation672
open Dots.I134.C672
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131

def load (dir : System.FilePath) (name path : String) : IO OriginalFile := do
  return ⟨path,(← IO.FS.readBinFile (dir/name))⟩

def verify (label : String) (ok : Bool) : IO Unit := do
  if !ok then throw (IO.userError label)
  IO.println ("PASS " ++ label)

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected original fixture path")
  let dir := System.FilePath.mk dir
  let one ← load dir "loaded-entry.yu" "entry.yu"
  let two ← load dir "two-loaded-entry.yu" "entry.yu"
  let none' ← load dir "unloaded-entry.yu" "entry.yu"
  let nested ← load dir "nested-entry.yu" "entry.yu"
  let deck ← load dir "flip-act.yu" "opdeck.yu"
  let twin ← load dir "flip-act.yu" "twin.yu"
  let wrongOp ← load dir "flip-other.yu" "opdeck.yu"
  let q : Query := ⟨"entry.yu",⟨44,56⟩⟩
  let some out := loadedRead [one,deck] q | throw (IO.userError "expected original provider")
  verify "exact original named provider is derived through one real mod edge" (out.provider.path == "opdeck.yu")
  let some entry := readEntry [one,deck] "entry.yu" | throw (IO.userError "expected original read")
  let [edge] := entry.children | throw (IO.userError "expected single child")
  verify "the exact original byte slice gives the load directive"
    (edge.declaredAt.path == "entry.yu" && edge.declaredAt.lo == 0 && edge.declaredAt.hi == 11 &&
      (one.bytes.extract edge.declaredAt.lo edge.declaredAt.hi).data == "mod opdeck;".toUTF8.data)
  verify "unloaded byte-identical twin and invalid UTF-8 in a different file cannot alter the provider"
    (loadedRead [twin,one,⟨"ignored.yu",ByteArray.mk #[255,0,128]⟩,deck] q == some out)
  verify "canonical declaration present in the bundle cannot replace an absent mod edge"
    ((loadedRead [none',deck] {q with window := ⟨31,43⟩}).isNone)
  verify "two loaded equal canonical declarations are not a unique provider"
    ((loadedRead [two,deck,twin] {q with window := ⟨55,67⟩}).isNone)
  verify "a loaded declaration from the same family but wrong operation cannot suffice"
    ((loadedRead [one,wrongOp,twin] q).isNone)
  verify "alternative on-disk layout is outside the archived loader"
    ((loadedRead [one,deck,⟨"opdeck/mod.yu",deck.bytes⟩] q).isNone)
  verify "unreadable or duplicate declared path cannot be supplied by an unreferenced twin"
    ((loadedRead [one,⟨"opdeck.yu",ByteArray.mk #[255,254]⟩,twin] q).isNone &&
      (loadedRead [one,deck,wrongOp,twin] q).isNone)
  let branch : OriginalFile := ⟨"nested.yu","mod opdeck;\n\nmy ok = true\n".toUTF8⟩
  verify "nested directory loading remains outside the inherited contract"
    ((loadedRead [nested,branch,deck] q).isNone)
