import OneProduct670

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
  let [a,b] := args | throw (IO.userError "expected C661 and C662 fixture directories")
  for (folder,name,want) in [(a,"entry.yu",true),(a,"extra-space.yu",true),(a,"utf8-prefix.yu",true),
      (a,"reserved-argument.yu",false),(b,"field-if-with-reserved-argument.yu",false)] do
    let file ← IO.FS.readBinFile (System.FilePath.mk folder/name)
    let raw := file.data.toList
    let some p := fixedSourcePlan raw | throw (IO.userError "expected terminal geometry")
    let f := port name p
    let files : List OriginalPayload := [⟨name,raw⟩]
    let q : OccurrenceQuery := ⟨name,21⟩
    let selected := admitOriginal f files q
    check s!"{name}: controlled projection cannot replace source grammar"
      (selected.isSome == want)
    if name == "entry.yu" then
      check "caller ordinal, physical child index and retained node-only ordinal are distinct"
        (selected.map (fun r => (r.site.ordinal,r.rawChild,r.rootOrdinal)) == some (21,3,1))
      let held := product name raw p
      let fail := fun different => (admitOriginal {f with parse := fun _ _ _ => some different} files q).isNone
      check "an unknown structural projection is not a successful empty projection"
        (fail {held with recoveries := none})
      check "equal geometry does not authorize a different original path or byte array"
        (fail {held with file := "other.yu"} &&
         fail {held with raw := 97::raw.drop 1})
      check "a remote byte position still vetoes when it belongs to the selected node"
        (fail {held with recoveries := some [⟨some 1,⟨14,18⟩⟩]} &&
         !(fail {held with recoveries := some [⟨some 0,⟨14,18⟩⟩]}))
      check "duplicate originals or duplicate packed sites cannot select one producer"
        ((admitOriginal f (files++files) q).isNone &&
         (admitOriginal {f with pack := fun fs => f.pack fs ++ f.pack fs} files q).isNone)
