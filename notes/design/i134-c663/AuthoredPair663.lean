import Yulang.GeneralDeclarativeI65I74SurfaceA2I134RecordView660

open Yulang
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open C660

namespace AuthoredPair663

def before := include_str "fixtures/before.yu"
def after := include_str "fixtures/after.yu"
def child := include_str "fixtures/h.yu"
def files (root : String) : List OriginalFile := [⟨"e.yu",root.toUTF8⟩,⟨"h.yu",child.toUTF8⟩]
def site (ordinal : Nat) : OriginalOccurrence := ⟨"e.yu",ordinal⟩
def originals : Option (PreludePacket × PreludePacket) := do
  let p ← runPrelude (files before) (site 15)
  let q ← runPrelude (files after) (site 16)
  return (p,q)


def summary (pr : PreludePacket × PreludePacket) : Nat × Nat × Nat × Nat :=
  (pr.1.graph.actualItem,pr.2.graph.actualItem,pr.1.graph.field,pr.2.graph.field)

end AuthoredPair663
open AuthoredPair663

def main : IO Unit := do
  let some (p,q) := originals | throw (IO.userError "missing original prelude")
  IO.println (p.graph.actualItem,q.graph.actualItem,p.graph.field,q.graph.field)
  let g := p.graph
  let h := q.graph
  unless summary (p,q) == (28,32,111,111) &&
    p.lexical.length == 7 && q.lexical.length == 8 &&
    g.edges.contains ⟨g.actualItem,g.actualItem,some g.field⟩ &&
    h.edges.contains ⟨h.actualItem,h.actualItem,some h.field⟩ &&
    (sourceRecordView g (.record "n" (.cycle g.actualItem))).isSome &&
    (sourceRecordView h (.record "n" (.cycle h.actualItem))).isSome &&
    (sourceRecordView g (.record "n" (.cycle h.actualItem))).isNone &&
    (sourceRecordView h (.record "n" (.cycle g.actualItem))).isNone do
    throw (IO.userError "no exact semantic/physical contrast")
  IO.println "PASS both authored graphs independently read; same source field, own ids accepted and crossed ids rejected"
