import BlockClose666
open Dots.I137.C666.DocJudge

def ensure (msg : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ msg) else throw <| IO.userError msg

def decideClose (s : String) (p : Nat) (c : BlockContext) : BlockDecision :=
  rawBlockClose s.toUTF8.data.toList p c

def main (args : List String) : IO Unit := do
  let c : BlockContext := ⟨true,true,2,2⟩
  let o := 19
  ensure "EOF after opening is a zero-width missing close, not a chunk"
    (decideClose "" o ⟨true,false,0,2⟩ == .missing o o &&
      committedClose (decideClose "" o c) == none)
  ensure "before entering the open block EOF is still text in this local judge"
    (decideClose "" o {c with afterOpen := false} == .text)
  ensure "a strict close permits horizontal suffix and then EOF"
    (decideClose "--- \t" o c == .close 19 22)
  ensure "the same EOF text is not a strict opening marker"
    (fromBytePrefix "--- \t".toUTF8.data.toList o (.lineStart 2) == none)
  ensure "CRLF after horizontal suffix is excluded from the committed close"
    (decideClose "--- \t\r\n本文" o c == .close 19 22)
  ensure "strict LF close requires a physical line start"
    (decideClose "---\n" o {c with atLineStart := false} == .text)
  ensure "a strictly deeper candidate is text"
    (decideClose "---\n" o {c with indent := 3} == .text)
  ensure "a strictly shallower candidate is text to this sink-free judge"
    (decideClose "---\n" o {c with indent := 1} == .text)
  ensure "a fourth hyphen leaves a non-horizontal suffix"
    (decideClose "----\n" o c == .text)
  ensure "a bare CR is not a close suffix terminator"
    (decideClose "---\r" o c == .text)
  ensure "Unicode whitespace is not strict ASCII suffix"
    (decideClose "---　\n" o c == .text)
  if args.length != 1 then throw <| IO.userError "one checked Rust-authored input required"
  let fixture ← IO.FS.readBinFile ⟨args.head!⟩
  let raw := fixture.data.toList
  let atClose := 9
  let endClose := 12
  ensure "pinned close fixture: only three close bytes are committed and suffix remains"
    (rawBlockClose (raw.drop atClose) atClose ⟨true,true,0,0⟩ == .close atClose endClose &&
      (raw.drop endClose).take 4 == [32,32,13,10])
