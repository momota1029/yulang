import Yulang.GeneralDeclarativeI65I74SurfaceA2I134UpperSealed655

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

private def require (s : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ s) else throw (IO.userError s)
private def txt (x : OriginalFile) : String := (String.fromUTF8? x.bytes).getD ""
private def edit (f : OriginalFile) (old new : String) : OriginalFile :=
  {f with bytes := ((txt f).replace old new).toUTF8}
private def q (f : OriginalFile) : OriginalOccurrence :=
  ⟨f.path,((txt f).splitOn "\n\n").length⟩

def main (args : List String) : IO Unit := do
  let root := args.head?.getD "notes/design/i134-c655/fixtures"
  let rd (n path : String) : IO OriginalFile := return ⟨path,← IO.FS.readBinFile (root++"/"++n++".yu")⟩
  let h ← rd "child" "h.yu"
  let a ← rd "field" "e.yu"
  let b ← rd "nominal" "e.yu"
  let c ← rd "collision" "e.yu"
  let k ← rd "child-k2" "h.yu"
  let some x := runRetainedPriority655 [a,h] (q a) | throw (IO.userError "sealed upper field")
  let some p := x.producer | throw (IO.userError "retained producer")
  require "authored root release and projection survive upper field and actual nonempty row"
    (checkRetainedPriority655 [a,h] (q a) x && x.wire.isSome &&
      p.release.base.complete && p.release.projection.isSome &&
      p.projection.owner == p.release.base.root &&
      p.source.recursion.annotation == "e" && p.source.consumer.argument == "x" &&
      p.release.left.body.text == "左" && p.release.right.body.text == "右")
  require "changing only upper receiver form leaves actual producer outcome unchanged"
    ((runRetainedPriority655 [b,h] (q b)).any fun y =>
      y.wire.isSome && y.producer.any (fun w => w.release == p.release && w.projection == p.projection))
  require "upper collision retains original producer but no consumer graph even with surrounding role K2 syntax"
    ((runRetainedPriority655 [c,k] (q c)).any fun y =>
      y.producer.isSome && y.wire.isNone &&
      match y.priority with | .upper (.checked _ _ (.collision ..)) => true | _ => false)
  let spoof := edit a "my a = [e::t].p ()" "my a = true"
  require "preliminary upper answer is not a retained-producer answer on a missing release"
    ((runPriority655 [spoof,h] (q spoof)).isSome && (runRetainedPriority655 [spoof,h] (q spoof)).isNone)
  let otherAnnot := edit a "my j(k: e)" "my j(k: absent)"
  require "written but unbacked producer annotation is rejected"
    ((runPriority655 [otherAnnot,h] (q otherAnnot)).isSome &&
      (runRetainedPriority655 [otherAnnot,h] (q otherAnnot)).isNone)
  let late := edit a "role R 'x:\n    type b = e\n    our x.r: () -> str\n    our x.r u = \"右\"\n\n" ""
  let late := edit late "role V 'x 'y:" ("role R 'x:\n    type b = e\n    our x.r: () -> str\n    our x.r u = \"右\"\n\nrole V 'x 'y:")
  require "a late authored role default does not switch the selected upper call"
    ((runRetainedPriority655 [late,h] (q late)).any fun y =>
       y.wire.isSome && y.producer.any fun w =>
         w.release.right.body.text == "右" && w.release.right.body.origin.isDefault &&
         w.release.right.body.origin.site != p.release.right.body.origin.site)
  let ordinary ← rd "ordinary" "e.yu"
  require "prior ordinary path is reported without the parallel upper producer tape"
    ((runRetainedPriority655 [ordinary,k] (q ordinary)).any fun y =>
      y.producer.isNone && y.wire.isNone && match y.priority with | .role _ => true | _ => false)
  require "submission may not erase the producer or fabricate a different retained release"
    (!checkRetainedPriority655 [a,h] (q a) {x with producer := none} &&
      !checkRetainedPriority655 [a,h] (q a) {x with producer := some {p with
        release := {p.release with extraWrites := []}}})
