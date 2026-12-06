import TapePlan668
open Dots.I137.C668 Dots.I137.C667.Mask Dots.I137.C666

def check (text : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ text) else throw (IO.userError text)

def bytes (s : String) : List UInt8 := s.toUTF8.data.toList

def synthetic (raw : List UInt8) (w : Range) (x : Three) (path : String) :
    OriginalWindowGuard.Observation :=
  let w' : OwnerShape.Span := ⟨w.lo,w.hi⟩
  let r : OwnerShape.Span := ⟨x.receiver.lo,x.receiver.hi⟩
  let f : OwnerShape.Span := ⟨x.field.lo,x.field.hi⟩
  let a : OwnerShape.Span := ⟨x.argument.lo,x.argument.hi⟩
  let b : OwnerShape.Tree := .node .bindingBody w' [.node .chain w'
    [.node .paren r [], .node .field f [], .node .argument a [.node .chain a [.node .paren a []]]]]
  ⟨path,raw,[.node true (.node .other w' [b])],some []⟩

def main (args : List String) : IO Unit := do
  if args.length ≠ 2 then throw (IO.userError "exact quoted fixture and archived control directory")
  let quoted ← IO.FS.readBinFile ⟨args[0]!⟩
  let d : System.FilePath := ⟨args[1]!⟩
  let reserved ← IO.FS.readBinFile (d / "reserved-argument.yu")
  let extra ← IO.FS.readBinFile (d / "extra-space.yu")
  let block ← IO.FS.readBinFile (d / "open-block-comment.yu")
  check "archived quoted punctuation retains exact recorded three physical ranges"
    ((tapePlan quoted.data.toList).map PhysicalPlan.spans ==
      some ⟨⟨1157,1188⟩,⟨1188,1195⟩,⟨1196,1211⟩⟩)
  check "archived extra-space retains all three ranges without canonical respelling"
    ((tapePlan extra.data.toList).map PhysicalPlan.spans ==
      some ⟨⟨1158,1181⟩,⟨1181,1188⟩,⟨1189,1203⟩⟩)
  check "archived prefix block stays rejected"
    (tapePlan block.data.toList == none)
  let raw := bytes "my x=\t (r /* = (). /* 雪). */ */ \"β).\").f (a)\n"
  let some p := tapePlan raw | throw (IO.userError "expected tagged comment-and-quote plan")
  check "a closed nested block and a literal can both contain counterfeit marks"
    (p.zones.length == 2 && broadPlan raw == none &&
      (raw.drop p.mark).take 2 == [41,46] && p.mark+1 == p.spans.field.lo)
  check "a fake marker inside the only comment cannot act as the actual field"
    (tapePlan (bytes "my x = (r /* ).f (a) */)\n") == none)
  check "two genuine code-marker spellings still fail uniqueness"
    (tapePlan (bytes "my x = (r).f (s).g (a)\n") == none)
  check "handle false equals/opener inside a block without erasing its physical bytes"
    ((tapePlan (bytes "my x /* = ( */ = (r).f (a)\n")).isSome)
  let s := synthetic raw p.window p.spans "model.yu"
  check "synthetic local tree agrees, separately from typed original masks"
    (alignTape "model.yu" raw s == some p)
  check "recovery collection unavailable gives neither an attestation nor a diagnostic"
    (alignTape "model.yu" raw {s with recovery := none} == none)
  check "zero-width missing at end blocks the same synthetic shape"
    (alignTape "model.yu" raw {s with recovery := some [⟨none,⟨p.window.hi,p.window.hi⟩⟩]} == none)
  let rr := reserved.data.toList
  let some rp := tapePlan rr | throw (IO.userError "reserved bytes should still have physical geometry")
  let rs := synthetic rr rp.window rp.spans "reserved-argument.yu"
  check "reserved physical plan cannot override reported historical missing nodes"
    (alignTape "reserved-argument.yu" rr
      {rs with recovery := some [⟨none,⟨1192,1192⟩⟩,⟨some 6,⟨1196,1196⟩⟩]} == none)
