import SourceAgreement667
open Dots.I137.C667.Mask Dots.I137.C666

def check (text : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ text) else throw (IO.userError text)

def bytes (s : String) : List UInt8 := s.toUTF8.data.toList

def shape (w r f a : OwnerShape.Span) : OwnerShape.Tree :=
  .node .other w [.node .bindingBody w [.node .chain w [
    .node .paren r [],.node .field f [],.node .argument a [.node .chain a [.node .paren a []]]
  ]]]

def snap (path : String) (raw : List UInt8) (cand : OwnerShape.Tree) : OriginalWindowGuard.Observation :=
  ⟨path,raw,[.token,.node true cand],some []⟩

def main (args : List String) : IO Unit := do
  let raw := bytes "x = (r).f (a)\n"
  let cad := shape ⟨0,13⟩ ⟨4,7⟩ ⟨7,9⟩ ⟨10,13⟩
  let ref := snap "x.yu" raw cad
  check "fully raw-derived coordinates agree with a synthetic known-local observation"
    ((verifySource "x.yu" raw ref).map PhysicalPlan.spans == some ⟨⟨4,7⟩,⟨7,9⟩,⟨10,13⟩⟩)
  check "unknown recovery is a genuine stopped state for automatic agreement"
    (verifySource "x.yu" raw {ref with recovery := none} == none)
  check "an in-window zero-width recovery rejects the internally derived plan"
    (verifySource "x.yu" raw {ref with recovery := some [⟨none,⟨13,13⟩⟩]} == none)
  check "separate syntactic window cannot be borrowed from a similar root"
    (verifySource "x.yu" raw
      (snap "x.yu" raw (shape ⟨0,13⟩ ⟨4,7⟩ ⟨7,8⟩ ⟨10,13⟩)) == none)
  check "same geometry in a different source is rejected"
    (verifySource "x.yu" (bytes "x = (r).f (b)\n") ref == none)
  if args.length ≠ 1 then throw (IO.userError "the exact audit fixture folder")
  let folder : System.FilePath := ⟨args.head!⟩
  let reserved ← IO.FS.readBinFile (folder / "reserved-argument.yu")
  let b := reserved.data.toList
  let auth := snap "reserved.yu" b (shape ⟨1145,1197⟩ ⟨1157,1180⟩ ⟨1180,1187⟩ ⟨1188,1197⟩)
  check "authored reserved has a raw plan but unknown Rust result does not count as agreement"
    ((autoPlan b).isSome && verifySource "reserved.yu" b {auth with recovery := none} == none)
  check "reported historical Missing rejects the actual raw plan and synthetic matching CST"
    (verifySource "reserved.yu" b {auth with recovery := some [⟨none,⟨1192,1192⟩⟩]} == none)
  let opened ← IO.FS.readBinFile (folder / "open-block-comment.yu")
  let c := opened.data.toList
  let invented := snap "comment.yu" c (shape ⟨1148,1205⟩ ⟨1160,1183⟩ ⟨1183,1190⟩ ⟨1191,1205⟩)
  check "prior open block cannot be overridden by a synthetic positive CST"
    (verifySource "comment.yu" c invented == none)
