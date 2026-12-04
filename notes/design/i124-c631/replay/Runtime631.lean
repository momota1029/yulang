import Yulang.GeneralDeclarativeI65I74SurfaceA2I124LegacyControls631

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.Tests

def fixture (n : String) : IO ByteArray := IO.FS.readBinFile ("../fixtures/" ++ n ++ ".yu")

def replayBytes (b : ByteArray) : Option (Source × Report × Wire) := do
  let f ← decode b
  let (r,w) ← replay631Compat f f.consumerRow
  some (f,r,w)

def verify (n : String) (v : Bool) : IO Unit := do
  if v then IO.println ("PASS " ++ n) else throw (IO.userError ("FAIL " ++ n))

def contentAt (b : ByteArray) (s : Site) (t : String) : Bool :=
  b.extract s.lo s.hi == t.toUTF8

def checkLabel (b : ByteArray) (f : Source) (c : Report) (w : Wire) : IO Unit := do
  let some p := w.blocked | throw (IO.userError "missing suspended reservation")
  let [r] := w.returns | throw (IO.userError "missing actual return")
  let [edge] := r.path | throw (IO.userError "not a single edge")
  verify "label outcome and accepted exact wire" (c.outcome == .rejectedK2 &&
    check631Compat b f.consumerRow c w)
  verify "default and explicit chosen in one original" (w.release.left.ty.origin.isDefault &&
    w.release.left.body.origin.isDefault && !w.release.right.ty.origin.isDefault &&
    !w.release.right.body.origin.isDefault && w.release.left.body.text == "既定左" &&
    w.release.right.body.text == "明示右")
  verify "default source versus explicit source byte slices"
    (contentAt b w.release.left.ty.origin.site "rose" &&
      contentAt b w.release.left.body.origin.site "\"既定左\"" &&
      contentAt b w.release.right.body.origin.site "\"明示右\"")
  verify "projection originates at reached where and actual RHS"
    (p.site.owner == r.point.owner && p.whereOrdinal == 0 && p.whereSite == r.point.site &&
     r.point.inspected == w.freshGraph.actualItem &&
     contentAt b p.whereSite "    where 'a: LeftLabel" &&
     contentAt b p.rhs "list 'a::out" &&
     p.namedEquation.ordinaryInput == "a" && p.namedEquation.role == "LeftLabel" &&
     p.namedEquation.child == p.whereOrdinal && p.namedEquation.member == "out" &&
     p.namedEquation.target == p.generated)
  verify "label has reservation but no cyclic-child write"
    (w.release.projection.isNone && w.release.extraWrites.isEmpty &&
      w.release.base.writes.all (·.address != p.generated))
  verify "exact fresh record edge; no generator in either edge list"
    (edge.src == w.freshGraph.actualItem && edge.target == edge.src && edge.field.isSome &&
      r.round == 1 && r.issuer == w.release.base.issuer &&
      (w.freshGraph.edges ++ w.freshGraph.rawEdges).all
        (fun e => e.src != p.generated && e.target != p.generated))
  let bad := fun u : Wire => !check631Compat b f.consumerRow c u
  verify "generated fresh output is not a return middle node"
    (bad {w with returns := [{r with path :=
       [{edge with target := p.generated},{edge with src := p.generated}]}]})
  verify "empty, missing and forged paths"
    (bad {w with returns := [{r with path := []}]} &&
      bad {w with returns := []} && bad {w with returns := [{r with path := [{edge with field := none}]}]})
  verify "actual edge attached to wrong endpoint and changed K2 position"
    (bad {w with returns := [{r with point := {r.point with inspected := edge.src+1}}]} &&
      bad {w with returns := [{r with point := {r.point with place := .child 1}}]})
  verify "stale round and foreign graph owner or issuer"
    (bad {w with freshGraph := {w.freshGraph with round := 0}, returns := [{r with round := 0}]} &&
      bad {w with returns := [{r with graphOwner := r.graphOwner+1}]} &&
      bad {w with returns := [{r with issuer := {r.issuer with owner := r.issuer.owner+1}}]})
  verify "fabricated owner, position or reservation address"
    (bad {w with blocked := some {p with holder := p.holder+1}} &&
      bad {w with blocked := some {p with rhs := {p.rhs with lo := p.rhs.lo+1}}} &&
      bad {w with blocked := some {p with generated := p.generated+1}} &&
      bad {w with blocked := some {p with namedEquation :=
        {p.namedEquation with target := w.freshGraph.actualItem}}})
  verify "raw bound cannot alias RHS or invent converse"
    (bad {w with freshGraph := {w.freshGraph with actualItem := w.freshGraph.rhs}} &&
     bad {w with freshGraph := {w.freshGraph with rawIntervals :=
        w.freshGraph.rawIntervals ++ [(w.freshGraph.actualItem,w.freshGraph.rhs)]}})
  verify "ordinary release requires exact current equality, grant and issuer"
    (bad {w with argumentRead := {w.argumentRead with equality := {w.argumentRead.equality with kind := .lower}}} &&
      bad {w with argumentRead := {w.argumentRead with equality := {w.argumentRead.equality with kind := .upper}}} &&
      bad {w with argumentRead := {w.argumentRead with grant := {w.argumentRead.grant with phase := 0}}} &&
      bad {w with release := {w.release with base := {w.release.base with complete := false}}})
  verify "wrong call and fake selection"
    (!check631Compat b (f.consumerRow+1) c w &&
      !check631Compat b f.consumerRow {c with outcome := .kept p.site.owner} w)
  verify "exact actual release use and recursion RHS byte spans"
    (contentAt b w.argumentRead.grant.useSite "prepared" &&
      contentAt b w.freshGraph.recCallSite "loop n" &&
      contentAt b w.freshGraph.fieldSite "next")

def checkKeep (b : ByteArray) (f : Source) (c : Report) (w : Wire) : IO Unit := do
  let .kept k := c.outcome | throw (IO.userError "keep not selected")
  let some p := w.release.projection | throw (IO.userError "producer has no projection")
  let [first,last] := w.release.extraWrites | throw (IO.userError "missing actual projection writes")
  verify "keep selected, exact same composed checker"
    (check631Compat b f.consumerRow c w && w.returns.isEmpty && w.blocked.isNone &&
       w.inspections.length == 1 && w.inspections.all (fun i => i.points.length == 1 &&
          i.points.all (fun v => v.owner == k && v.place == .root)))
  verify "explicit overrides two written defaults; other child uses defaults"
    (!w.release.left.ty.origin.isDefault && !w.release.left.body.origin.isDefault &&
      w.release.left.body.text == "明示左" && w.release.right.body.origin.isDefault &&
      w.release.right.ty.origin.isDefault && w.release.right.body.text == "既定右" &&
      contentAt b w.release.left.body.origin.site "\"明示左\"" &&
      contentAt b w.release.right.body.origin.site "\"既定右\"")
  verify "real written generated address then list witness; one nominal release"
    (first.address == p.generated && last.address == p.outputSlot &&
      first.value == .nominal w.release.left.ty.enumRow &&
      last.value == .singletonList w.release.left.ty.enumRow &&
      p.generated != w.argumentRead.equality.left && p.outputSlot != w.argumentRead.equality.left &&
      w.argumentRead.read == w.release.left.ty.enumRow &&
      contentAt b first.site "list 'a::out" && contentAt b last.site "list 'a::out" &&
      contentAt b p.whereSite "    where 'a: LeftLabel(out = 'x)")
  verify "refuse claimed default over explicit or forged projection write"
    (!check631Compat b f.consumerRow c {w with release := {w.release with
      left := {w.release.left with body := {w.release.left.body with
        origin := {w.release.left.body.origin with isDefault := true}}}}} &&
     !check631Compat b f.consumerRow c {w with release := {w.release with extraWrites := [last,first]}})
  verify "refuse attaching a fabricated return to root"
    (!check631Compat b f.consumerRow c {w with returns := [⟨
        (w.inspections.flatMap Inspection.points).headD ⟨f.consumerRow,k,.root,⟨0,0⟩,"",0,0⟩,f.recRow,1,w.release.base.issuer,[]⟩]})

def run : IO Unit := do
  let lb ← fixture "label-default"
  let kb ← fixture "keep-explicit"
  let some (lf,lc,lw) := replayBytes lb | throw (IO.userError "label replay failed")
  let some (kf,kc,kw) := replayBytes kb | throw (IO.userError "keep replay failed")
  checkLabel lb lf lc lw
  checkKeep kb kf kc kw
  let ak ← fixture "keep-default"
  let al ← fixture "label-explicit"
  verify "both defaults/explicit distributions independently run"
    ((replayBytes ak).isSome && (replayBytes al).isSome)
  let tied ← fixture "label-two-heads"
  let some (tf,tc,tw) := replayBytes tied | throw (IO.userError "tied rejection missing")
  verify "K2 precedes ambiguity with two root hits"
    ((tw.candidates.filter Seat.hit).length == 2 && (selected tw.candidates).isNone &&
      tc.outcome == .rejectedK2 && check631Compat tied tf.consumerRow tc tw)
  for n in ["undeclared-member","wrong-impl-type","wrong-explicit-body",
      "wrong-recursion-callee","wrong-annotation","wrong-release-use"] do
    let b ← fixture n
    verify (n ++ " decodes as source, but guards reject") ((decode b).isSome && (replayBytes b).isNone)
  let newField ← fixture "relabel-field"
  let some (nf,nc,nw) := replayBytes newField | throw (IO.userError "changed field should replay")
  verify "same source layout with changed field has a different real graph"
    (nw.freshGraph.field != lw.freshGraph.field && check631Compat newField nf.consumerRow nc nw &&
      !check631Compat newField lf.consumerRow lc lw)
  IO.println ("label: " ++ reprStr (lc.producer,lc.consumer,lw.blocked,lw.returns))
  IO.println ("keep: " ++ reprStr (kc.producer,kc.consumer,kw.release.projection,kw.release.extraWrites))

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.Tests

def main := Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.Tests.run
