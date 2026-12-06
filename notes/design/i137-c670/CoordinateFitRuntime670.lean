import CoordinateFit670

open Dots.I137.C668 Dots.I137.C666 Dots.I137.C667.Mask Dots.I137.C669 Dots.I137.C670

def check (label : String) (ok : Bool) : IO Unit :=
  if ok then IO.println s!"PASS {label}" else throw (IO.userError label)

structure Product where
  file : String
  raw : Bytes
  entries : List HeldRoot.Entry
  recoveries : Option (List I137Observer662.Recovery)

def product (path : String) (raw : Bytes) (p : FieldPacket) : Product :=
  let w : OwnerShape.Span := ⟨p.window.lo,p.window.hi⟩
  let t := p.proposal.spans
  let r : OwnerShape.Span := ⟨t.receiver.lo,t.receiver.hi⟩
  let f : OwnerShape.Span := ⟨t.field.lo,t.field.hi⟩
  let a : OwnerShape.Span := ⟨t.argument.lo,t.argument.hi⟩
  let chain : OwnerShape.Tree := .node .chain w [
    .node .paren r [],.node .field f [],.node .argument a [.node .chain a [.node .paren a []]]]
  let owner : OwnerShape.Tree := .node .other w [.node .bindingBody w [chain]]
  ⟨path,raw,[.token,.node false (.node .other ⟨0,0⟩ []),.token,.node true owner],some []⟩

def port (path : String) (p : FieldPacket) : FrontEnd Product :=
  ⟨fun _ => [⟨path,21,p.window⟩],
   fun _ file raw => some (product file raw p), Product.file,Product.raw,Product.entries,Product.recoveries⟩

def main (args : List String) : IO Unit := do
  let [a] := args | throw (IO.userError "expected C661 fixture directory")
  let dir := System.FilePath.mk a
  for file in ["entry.yu","extra-space.yu","utf8-prefix.yu","field-entry.yu","companion-entry.yu"] do
    let b ← IO.FS.readBinFile (dir/file)
    let raw := b.data.toList
    let some plan := fixedSourcePlan raw | throw (IO.userError "raw plan")
    let f := port file plan
    let some a := admitOriginal f [⟨file,raw⟩] ⟨file,21⟩ | throw (IO.userError "controlled admission")
    let ps := sourceCoordinates a
    check s!"{file}: all eight verified coordinates stay inside the exact byte array"
      (ps.length == 8 && ps.all (fun i => i < raw.length) &&
        ps.map Coordinate.castAncestor == ps &&
        Coordinate.checkedChild a.rawChild == some a.rawChild &&
        Coordinate.reserveOrdinal a.rootOrdinal == some (a.rootOrdinal+1))
  check "record ordinal budget is independent of a valid bounded ancestor and raw child"
    (Coordinate.observationPath [0,1] 2 == some [0,1,2] &&
      Coordinate.emitCoordinate (Coordinate.u32Modulus-1) [0,1] 2 == none)
  check "an overflowing raw child cannot enter through the modular ancestor cast"
    (Coordinate.castAncestor (Coordinate.u32Modulus+2) == 2 &&
       Coordinate.checkedChild (Coordinate.u32Modulus+2) == none)
