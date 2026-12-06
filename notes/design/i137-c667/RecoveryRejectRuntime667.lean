import RecoveryReject667
open Dots.I137.C667.Mask Dots.I137.C666

def check (text : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ text) else throw (IO.userError text)

def synthetic (raw : List UInt8) : OriginalWindowGuard.Observation :=
  let r : OwnerShape.Span := ⟨1157,1180⟩
  let f : OwnerShape.Span := ⟨1180,1187⟩
  let a : OwnerShape.Span := ⟨1188,1197⟩
  let w : OwnerShape.Span := ⟨1145,1197⟩
  let body : OwnerShape.Tree := .node .bindingBody w [.node .chain w
    [.node .paren r [], .node .field f [], .node .argument a [.node .chain a [.node .paren a []]]]]
  ⟨"reserved-argument.yu",raw,[.node true (.node .other w [body])],some []⟩

def run (raw : List UInt8) (obs : OriginalWindowGuard.Observation) : Option Three :=
  scopedAgreement "reserved-argument.yu" raw ⟨1145,1197⟩ 1157 1179 [] obs

def main (args : List String) : IO Unit := do
  if args.length != 1 then throw (IO.userError "one pinned reserved-argument fixture needed")
  let raw ← IO.FS.readBinFile ⟨args.head!⟩
  let raw := raw.data.toList
  let ref := synthetic raw
  let result : Three := ⟨⟨1157,1180⟩,⟨1180,1187⟩,⟨1188,1197⟩⟩
  check "exact reserved original retains all three unparsed physical byte windows"
    (guardedAt raw ⟨1145,1197⟩ 1157 1179 [] == some result)
  check "a synthesized clean hold illustrates why physical match is not authentic evidence"
    (run raw ref == some result)
  check "historically reported first Missing rejects without an asserted owner"
    (run raw {ref with recovery := some [⟨none,⟨1192,1192⟩⟩]} == none)
  check "historically reported second Missing rejects even with a different asserted owner"
    (run raw {ref with recovery := some [⟨some 19,⟨1196,1196⟩⟩]} == none)
  check "a zero-width Missing at the closed end of the physical window rejects"
    (run raw {ref with recovery := some [⟨none,⟨1197,1197⟩⟩]} == none)
  check "one byte beyond that end is outside when the owner is unknown"
    (run raw {ref with recovery := some [⟨none,⟨1198,1198⟩⟩]} == some result)
  check "a positive error starting at the half-open right edge remains outside"
    (run raw {ref with recovery := some [⟨none,⟨1197,1198⟩⟩]} == some result)
  check "unknown projection rejects without pretending there are zero recoveries"
    (run raw {ref with recovery := none} == none)
