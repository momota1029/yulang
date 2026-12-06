import OccurrenceBridge668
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
  let d : System.FilePath := ⟨args[1]!⟩
  let file ← IO.FS.readBinFile (d / "extra-space.yu")
  let raw := file.data.toList
  let some p := tapePlan raw | throw (IO.userError "physical plan for extra-space")
  let name := "extra-space.yu"
  let q : OccurrenceQuery := ⟨name,21⟩
  let s : LexicalSite := ⟨name,21,p.window⟩
  let initial := synthetic raw p.window p.spans name
  let before : List HeldRoot.Entry :=
    [.token,.node false (.node .other ⟨0,5⟩ []),.token]
  let observed := {initial with entries := before ++ initial.entries}
  let run := bindOccurrence [s] q raw
  check "lexical ordinal 21, synthetic raw child 3, and synthetic node-only root ordinal 1 stay separate"
    ((run observed).map (fun x => (x.lexicalSite.ordinal,x.rawChildIndex,x.directRootOrdinal)) ==
      some (21,3,1))
  check "same-root recovery outside the byte window still rejects (using root ordinal 1)"
    (run {observed with recovery := some [⟨some 1,⟨2,2⟩⟩]} == none)
  check "an outside-window recovery with numeric lexical ordinal is not relabelled as same-root"
    ((run {observed with recovery := some [⟨some 21,⟨2,2⟩⟩]}).isSome)
  check "physical interference rejects even without an owner ordinal"
    (run {observed with recovery := some [⟨none,⟨p.window.lo,p.window.lo⟩⟩]} == none)
  check "wrong requested ordinal never reaches the valid supplied shape"
    (bindOccurrence [s] {q with ordinal := 20} raw observed == none)
  check "wrong lexical site byte window cannot be repaired by a same-root observation"
    (bindOccurrence [{s with window := ⟨p.window.lo+1,p.window.hi⟩}] q raw observed == none)
  check "ambiguous duplicate site list is refused even if both sites spell the same bounds"
    (bindOccurrence [s,s] q raw observed == none)
  check "missing recovery collection refuses proof of a clean result"
    (run {observed with recovery := none} == none)
  check "a wrong source path cannot borrow the same exact original payload"
    (run {observed with sourcePath := "elsewhere.yu"} == none)
