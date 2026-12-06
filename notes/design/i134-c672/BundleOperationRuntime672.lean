import BundleOperation672

open Dots.I134.C672 Dots.I134.C671 Dots.I134.C670 Dots.I137.C669 Dots.I137.C667.Mask

private def check (label : String) (v : Bool) : IO Unit := do
  if !v then throw (IO.userError label)
  IO.println ("PASS " ++ label)

private def load (dir : System.FilePath) (p : String) : IO File := do
  return ⟨p, (← IO.FS.readBinFile (dir/p)).data.toList⟩

def main (args : List String) : IO Unit := do
  let [root] := args | throw (IO.userError "fixture directory required")
  let d := System.FilePath.mk root
  let b ← load d "flip-body.yu"
  let a ← load d "flip-act.yu"
  let wrongOp ← load d "flip-other.yu"
  let wrongFam ← load d "flop-act.yu"
  let ask : Query := ⟨b.path, ⟨30,42⟩⟩
  let expect : Result := ⟨b,a,⟨"flip".toUTF8.data.toList,"coin".toUTF8.data.toList⟩⟩
  check "whole byte originals recover exactly the declaration file without a submitted name" 
    (bundleRead [wrongFam,b,a,wrongOp] ask == some expect)
  check "reordering the original file table leaves this result unchanged"
    (bundleRead [a,wrongOp,b,wrongFam] ask == some expect)
  check "a different operation in the same family is insufficient"
    ((bundleRead [b,wrongOp] ask).isNone)
  check "the same operation in a different family is insufficient"
    ((bundleRead [b,wrongFam] ask).isNone)
  let duplicate := {a with path := "second-flip-act.yu"}
  check "two distinct original provider occurrences with equal bytes are not one"
    ((bundleRead [a,b,duplicate] ask).isNone)
  check "repeated same payload is not one source occurrence"
    ((bundleRead [a,b,a] ask).isNone)
  check "a nonmatching duplicate at the provider path is also rejected"
    ((bundleRead [a,b,{wrongOp with path := a.path}] ask).isNone)
  check "a duplicate original consumer path is rejected"
    ((bundleRead [a,b,b] ask).isNone)
  check "body window is located in bytes, not the number of Unicode characters"
    ((bundleRead [a,b] {ask with window := ⟨28,40⟩}).isNone)
