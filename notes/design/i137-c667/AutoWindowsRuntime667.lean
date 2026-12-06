import AutoWindows667
open Dots.I137.C667.Mask

def check (text : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ text) else throw (IO.userError text)

def bytes (s : String) : List UInt8 := s.toUTF8.data.toList

def test (input : List UInt8) (expect : Option Three) : Bool :=
  (autoPlan input).map PhysicalPlan.spans == expect

def main (args : List String) : IO Unit := do
  check "more than one unmasked right-parenthesis dot candidate is outside this envelope"
    (autoPlan (bytes "my x = (r).f (a).g (b)\n") == none)
  check "multiple outer opener needles are not resolved by arbitrary first match"
    (autoPlan (bytes "my x = (q = (r)).f (a)\n") == none)
  check "a second terminal quote region is outside the represented automatic envelope"
    (autoPlan (bytes "x = (\"a\" ++ \"b\").f (a)\n") == none)
  check "without any quote or supplied positions a simple physical candidate is recovered"
    (test (bytes "x = (r).f (v)\n") (some ⟨⟨4,7⟩,⟨7,9⟩,⟨10,13⟩⟩))
  if args.length != 2 then throw (IO.userError "the earlier fixture folder and quoted-punctuation source")
  let d : System.FilePath := ⟨args.head!⟩
  let expected : List (String × Option Three) :=
    [("reserved-argument",some ⟨⟨1157,1180⟩,⟨1180,1187⟩,⟨1188,1197⟩⟩),
     ("extra-space",some ⟨⟨1158,1181⟩,⟨1181,1188⟩,⟨1189,1203⟩⟩),
     ("open-block-comment",none)]
  for (name,result) in expected do
    let b ← IO.FS.readBinFile (d / (name++".yu"))
    check ("original raw plan without supplied offsets: " ++ name) (test b.data.toList result)
  let quoted ← IO.FS.readBinFile ⟨args[1]!⟩
  let expectedQuoted : PhysicalPlan :=
    ⟨⟨1145,1211⟩,[⟨1173,1186⟩],1157,1187,⟨⟨1157,1188⟩,⟨1188,1195⟩,⟨1196,1211⟩⟩⟩
  check "quoted counterfeit source yields the later marker with an internally derived mask"
    (autoPlan quoted.data.toList == some expectedQuoted)
