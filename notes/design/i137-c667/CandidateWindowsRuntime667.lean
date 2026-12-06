import CandidateWindows667
open Dots.I137.C667.Mask

def check (text : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ text) else throw (IO.userError text)

def bytes (s : String) : List UInt8 := s.toUTF8.data.toList

def main (args : List String) : IO Unit := do
  let plain := bytes "x (r).f (v)\n"
  check "a byte-only three-span candidate excludes the separator itself"
    (guardedAt plain ⟨0,11⟩ 2 4 [] == some ⟨⟨2,5⟩,⟨5,7⟩,⟨8,11⟩⟩)
  check "the same shape admits an ASCII tab gap"
    (guardedAt (bytes "x (r).f\t(v)\n") ⟨0,11⟩ 2 4 [] ==
      some ⟨⟨2,5⟩,⟨5,7⟩,⟨8,11⟩⟩)
  check "no horizontal separator is outside this raw fixture envelope"
    (guardedAt (bytes "x (r).f(v)\n") ⟨0,10⟩ 2 4 [] == none)
  check "a non-ASCII field candidate is outside the plain raw fixture envelope"
    (guardedAt (bytes "x (r).東 (v)\n") ⟨0,13⟩ 2 4 [] == none)
  check "a different final source byte does not leave the same physical argument shape"
    (guardedAt (bytes "x (r).f (v]\n") ⟨0,11⟩ 2 4 [] == none)
  if args.length != 2 then throw (IO.userError "one pinned authored source and one earlier fixture folder")
  let b ← IO.FS.readBinFile ⟨args.head!⟩
  let raw := b.data.toList
  let some s := String.fromUTF8? ((raw.drop 1173).toByteArray) |
    throw (IO.userError "source anchor UTF-8")
  let some mask := completeLiteralRange 1173 s | throw (IO.userError "source quote mask under local model")
  check "authored quoted punctuation fails at the fake inner delimiter"
    (guardedAt raw ⟨1145,1211⟩ 1157 1178 [mask] == none)
  check "authored quoted punctuation has the three expected byte windows outside the mask"
    (guardedAt raw ⟨1145,1211⟩ 1157 1187 [mask] ==
      some ⟨⟨1157,1188⟩,⟨1188,1195⟩,⟨1196,1211⟩⟩)
  let folder : System.FilePath := ⟨args[1]!⟩
  let shapes : List (String × Range × Nat × Nat × Three) := [
    ("extra-space",⟨1145,1203⟩,1158,1180,⟨⟨1158,1181⟩,⟨1181,1188⟩,⟨1189,1203⟩⟩),
    ("reserved-argument",⟨1145,1197⟩,1157,1179,⟨⟨1157,1180⟩,⟨1180,1187⟩,⟨1188,1197⟩⟩),
    ("open-block-comment",⟨1148,1205⟩,1160,1182,⟨⟨1160,1183⟩,⟨1183,1190⟩,⟨1191,1205⟩⟩)]
  for (name,w,o,k,t) in shapes do
    let b ← IO.FS.readBinFile (folder / (name ++ ".yu"))
    check ("the byte-only fixture shape exists even without proving syntax or state: " ++ name)
      (guardedAt b.data.toList w o k [] == some t)
