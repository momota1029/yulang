import IncomingScope667
open Dots.I137.C667.Mask

def check (text : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ text) else throw (IO.userError text)

def bytes (s : String) : List UInt8 := s.toUTF8.data.toList

def main (args : List String) : IO Unit := do
  check "source with no prior physical line starts at the conservative root"
    (incoming (bytes "x (r).f (a)\n"))
  check "open multiline comment across the last LF is not a clean prior state"
    (!incoming (bytes "/* β\nx (r).f (a)\n"))
  check "closed nested ordinary comments do not poison a clean preceding source region"
    (incoming (bytes "/* 日 /* α */ ok */\nx (r).f (a)\n"))
  check "invalid UTF-8 in the earlier region is not silently normalized"
    (!incoming (255::bytes "\nx (r).f (a)\n"))
  if args.length != 2 then throw (IO.userError "one actual fixture folder and one authored quoted fixture")
  let prior : System.FilePath := ⟨args.head!⟩
  let oldCases := [("reserved-argument",true),("extra-space",true),("open-block-comment",false)]
  for (n,ok) in oldCases do
    let raw ← IO.FS.readBinFile (prior / (n++".yu"))
    check ("the exact earlier source region yields the expected conservative class: " ++ n)
      (incoming raw.data.toList == ok)
  let q ← IO.FS.readBinFile ⟨args[1]!⟩
  check "the exact quoted-punctuation source has a clean preceding root region"
    (incoming q.data.toList)
