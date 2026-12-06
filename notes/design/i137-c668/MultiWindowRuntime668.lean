import MultiWindow668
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
  check "unchanged quoted source retains genuine recorded physical receiver/field/argument"
    ((broadPlan quoted.data.toList).map PhysicalPlan.spans ==
      some ⟨⟨1157,1188⟩,⟨1188,1195⟩,⟨1196,1211⟩⟩)
  check "unchanged extra-space retains three source coordinates"
    ((broadPlan extra.data.toList).map PhysicalPlan.spans ==
      some ⟨⟨1158,1181⟩,⟨1181,1188⟩,⟨1189,1203⟩⟩)
  let raw := bytes "my x=\t  (r \"中= ().\" \"β).\").f (a)\n"
  let some p := broadPlan raw | throw (IO.userError "expected wide-gap multiple-literal plan")
  check "multiple literal masks do not lend a fake opener or fake field marker"
    (p.zones.length == 2 && p.opener == 8 && raw[p.mark]? == some 41 &&
      (raw.drop p.mark).take 2 == [41,46] && bindingPlan raw == none)
  check "both zero gap and mixed horizontal gap are byte-fixture shapes, not syntax claims"
    ((broadPlan (bytes "my x=(r).f (a)\n")).isSome &&
      (broadPlan (bytes "my x=\t (r).f (a)\n")).isSome)
  check "a nonhorizontal separator is not skipped"
    (broadPlan (bytes "my x=,(r).f (a)\n") == none)
  check "two unmasked opener spellings fail uniqueness"
    (broadPlan (bytes "my x=(r = (s)).f (a)\n") == none)
  check "unscanned closed block-comment punctuation is conservative, not silently borrowed"
    (broadPlan (bytes "my x=(r /* ). */).f (a)\n") == none)
  let s := synthetic raw p.window p.spans "model.yu"
  check "provided synthetic same-root shape agrees without pretending to attest a parser run"
    (broadAgreement "model.yu" raw s == some p)
  check "projection unavailable is distinct from no projected errors"
    (broadAgreement "model.yu" raw {s with recovery := none} == none)
  check "same physical byte geometry from a different path is not borrowed"
    (broadAgreement "elsewhere.yu" raw s == none)
  let rr := reserved.data.toList
  let some rp := broadPlan rr | throw (IO.userError "reserved bytes should have geometry")
  let rs := synthetic rr rp.window rp.spans "reserved-argument.yu"
  check "known historical Missing positions override raw reserved-argument geometry"
    (broadAgreement "reserved-argument.yu" rr
      {rs with recovery := some [⟨none,⟨1192,1192⟩⟩,⟨some 6,⟨1196,1196⟩⟩]} == none)
