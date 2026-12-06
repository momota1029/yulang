import AutomaticMasks667
open Dots.I137.C667.Mask

def check (text : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ text) else throw (IO.userError text)

def bytes (s : String) : List UInt8 := s.toUTF8.data.toList

def main (args : List String) : IO Unit := do
  check "quote-free terminal may use the empty mask list within this envelope"
    (automaticMasks (bytes "my x = r.f (a)\n") == some [])
  check "one completed normal literal yields its exact native mask"
    (automaticMasks (bytes "my x = \"α\"\n") == some [⟨7,11⟩])
  check "a second unhandled quote rules out the one-mask envelope"
    (automaticMasks (bytes "my x = \"α\" ++ \"β\"\n") == none)
  check "a close-looking string under line comment does not become an automatic mask"
    (automaticMasks (bytes "// my x = \"α\"\n") == none)
  if args.length ≠ 2 then throw (IO.userError "quoted source and audit fixture folder required")
  let q ← IO.FS.readBinFile ⟨args.head!⟩
  check "original quoted-punctuation source certifies one complete native mask"
    (automaticMasks q.data.toList == some [⟨1173,1186⟩])
  let d : System.FilePath := ⟨args[1]!⟩
  let rows : List (String × Option (List Range)) :=
    [("reserved-argument",some []),("extra-space",some []),("open-block-comment",none)]
  for (name,target) in rows do
    let b ← IO.FS.readBinFile (d / (name++".yu"))
    check ("scoped terminal quote stage on exact original " ++ name) (automaticMasks b.data.toList == target)
