import IfMissing664

open Dots.I137.C664.IfMissing

def ensure (label : String) (b : Bool) : IO Unit :=
  if b then IO.println s!"PASS {label}"
  else throw <| IO.userError label

def main : List String → IO Unit
  | [f] => do
    let raw ← IO.FS.readBinFile f
    let some s := String.fromUTF8? raw | throw <| IO.userError "fixture UTF-8"
    let [pre, ""] := s.splitOn "(if else)\n" | throw <| IO.userError "original terminal bytes"
    ensure "exact original file roundtrip and single selected terminal suffix"
      (raw == (pre ++ "(if else)\n").toUTF8 && raw.size == 1198)
    ensure "original fixture positions are the payload points"
      (missingPair pre.utf8ByteSize 1 0 == ((1192, 1192), (1196, 1196)))
    let moved := (pre ++ "雪").utf8ByteSize
    ensure "three added UTF-8 bytes before the terminal move both points by three"
      (missingPair moved 1 0 == ((1195, 1195), (1199, 1199)))
    ensure "extra gap before else moves both points"
      (missingPair pre.utf8ByteSize 2 0 == ((1193, 1193), (1197, 1197)))
    ensure "extra gap after else moves only its body point"
      (missingPair pre.utf8ByteSize 1 1 == ((1192, 1192), (1197, 1197)))
    ensure "ordinary identifier admission does not consume an active else stop"
      (condition .activeElse true == .unreadMissing)
    ensure "without the contextual stop the otherwise identical NUD enters"
      (condition .otherwise true == .readyNud)
  | _ => throw <| IO.userError "expected fixture path"
