import BindingHead667
open Dots.I137.C667.Mask

def check (text : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ text) else throw (IO.userError text)

def bytes (s : String) : List UInt8 := s.toUTF8.data.toList

def main (args : List String) : IO Unit := do
  check "ASCII my followed by a tab can mark the physical terminal binding candidate"
    (terminalMy (bytes "my\tx = (r).f (a)\n"))
  check "my with punctuation is not a raw binding marker"
    (!terminalMy (bytes "my? x = (r).f (a)\n"))
  check "a my spelling after a preceded line-comment marker is not the terminal head"
    (!terminalMy (bytes "// my x = (r).f (a)\n"))
  check "a later my marker in the middle of a line is not borrowed"
    (!terminalMy (bytes "x; my y = (r).f (a)\n"))
  if args.length ≠ 1 then throw (IO.userError "the exact audit fixture folder")
  let d : System.FilePath := ⟨args.head!⟩
  let line ← IO.FS.readBinFile (d / "line-comment.yu")
  check "actual line-comment raw occurrence is eliminated by the extra terminal head guard"
    ((autoPlan line.data.toList).isSome && bindingPlan line.data.toList == none)
  let valid ← IO.FS.readBinFile (d / "extra-space.yu")
  check "original extra-space leaves a raw physical binding plan without treating it as syntax"
    ((bindingPlan valid.data.toList).isSome)
  let noCall ← IO.FS.readBinFile (d / "no-call.yu")
  check "original no-call has my head but cannot supply the other physical markers"
    (terminalMy noCall.data.toList && bindingPlan noCall.data.toList == none)
  let reserved ← IO.FS.readBinFile (d / "reserved-argument.yu")
  check "reserved argument still passes physical binding geometry, not the recovery check"
    ((bindingPlan reserved.data.toList).isSome)
