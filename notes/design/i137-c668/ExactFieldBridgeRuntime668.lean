import ExactFieldBridge668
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
  if args.length ≠ 2 then throw (IO.userError "exact C662 and C661 fixture directories")
  let d : System.FilePath := ⟨args[0]!⟩
  let old : System.FilePath := ⟨args[1]!⟩
  let archived ← IO.FS.readBinFile (d / "field-if.yu")
  let reserved ← IO.FS.readBinFile (old / "reserved-argument.yu")
  let raw := bytes "my x = (r \"中).\").ok? (a)\n"
  let some p := fixedSourcePlan raw | throw (IO.userError "question suffix field plan")
  let s := synthetic raw p.window p.proposal.spans "example.yu"
  check "suffix field can pass the new layout against a synthetic single-owner tree"
    (tapePlan raw == none && alignFixedSource "example.yu" raw s == some p)
  check "field suffix and opaque UTF-8 marker do not defeat missing checks"
    (alignFixedSource "example.yu" raw
      {s with recovery := some [⟨none,⟨p.window.hi,p.window.hi⟩⟩]} == none)
  check "the same spelling in different bytes and path cannot borrow a receipt"
    (alignFixedSource "other.yu" raw s == none &&
      alignFixedSource "example.yu" (bytes "my x = (r \"中).\").ok? (b)\n") s == none)
  check "known recovery projection cannot be synthesized from the improved byte geometry"
    (alignFixedSource "example.yu" raw {s with recovery := none} == none)
  let src := archived.data.toList
  check "original .if receives the same physical plan as the prior small oracle"
    ((fixedSourcePlan src).map (fun x => x.proposal.spans) ==
      (tapePlan src).map PhysicalPlan.spans && (fixedSourcePlan src).isSome)
  let rr := reserved.data.toList
  let some r := fixedSourcePlan rr | throw (IO.userError "negative should still have bytes")
  let auth := synthetic rr r.window r.proposal.spans "reserved-argument.yu"
  check "archived bad argument still rejected if the historical missing node is supplied separately"
    (alignFixedSource "reserved-argument.yu" rr
     {auth with recovery := some [⟨some 87,⟨1192,1192⟩⟩]} == none)
