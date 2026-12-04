import Yulang.GeneralDeclarativeI65I74SurfaceA2I124Run631

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Test631

def require (name : String) (value : Bool) : IO Unit :=
  if value then IO.println ("PASS " ++ name) else throw (IO.userError ("FAIL " ++ name))

def load (n : String) : IO (ByteArray × Source) := do
  let bytes ← IO.FS.readBinFile ("../fixtures/" ++ n ++ ".yu")
  let some f := decode bytes | throw (IO.userError (n ++ " decode failed"))
  return (bytes,f)

def run : IO Unit := do
  for n in ["label-plain-first","label-plain-last"] do
    let (bytes,f) ← load n
    let some (c,w) := I124.run f f.consumerRow | throw (IO.userError (n ++ " no report"))
    let [r] := w.decisionInput.returns | throw (IO.userError (n ++ " lacks one return"))
    let some q := w.blocked | throw (IO.userError (n ++ " lacks blocked reservation"))
    require (n ++ " old replay fails at shape; new checker gives K2; two hits")
      ((I123.replay f f.consumerRow).isNone && check bytes f.consumerRow c w &&
        c.outcome == .rejectedK2 && (w.decisionInput.candidates.filter Seat.hit).length == 2)
    require (n ++ " genuine return belongs to written where, not generated cell")
      (r.point.owner == q.site.owner && r.point.site == q.whereSite &&
       r.point.inspected == w.freshGraph.actualItem && w.release.extraWrites.isEmpty &&
       q.namedEquation.target == q.generated &&
       (w.freshGraph.edges ++ w.freshGraph.rawEdges).all
         (fun e => e.src != q.generated && e.target != q.generated))
    require (n ++ " forged early inputs and safe-side winner refused")
      (!check bytes f.consumerRow c {w with decisionInput := {w.decisionInput with inputs := []}} &&
       !check bytes f.consumerRow {c with outcome := .kept q.site.owner} w &&
       !check bytes f.consumerRow {c with outcome := .ambiguous} w)
  let (bytes,f) ← load "keep-two-ordinary-heads"
  let some (c,w) := I124.run f f.consumerRow | throw (IO.userError "keep tie missing")
  require "two capture-only heads, different outputs, no return and no winner"
    (check bytes f.consumerRow c w && c.outcome == .ambiguous &&
      (w.decisionInput.candidates.filter Seat.hit).length == 2 &&
      w.decisionInput.returns.isEmpty && w.blocked.isNone &&
      !check bytes f.consumerRow {c with outcome := .kept 0} w)
  let (_,f) ← load "label-malformed-safe-default"
  let some (p,b,a,g) := (do
    let p ← projectionAt f
    let b ← produce f p
    let a ← read f b
    let g ← fresh f a
    some (p,b,a,g)) | throw (IO.userError "malformed safe-side control did not reach fresh")
  let e := early f g b.base.issuer
  require "malformed safe default: early K2 and separate declaration guard"
    (earlyDecision e == some .rejectedK2 &&
      (e.candidates.filter Seat.hit).length == 2 && a.round == 1 &&
      ((e.candidates.filter Seat.hit).mapM (inspectMetadata f p g)).isNone &&
      (I124.run f f.consumerRow).isNone)

  let (bytes,move) ← load "keep-reached-moved-projection"
  let some (mc,mw) := I124.run move move.consumerRow | throw (IO.userError "moved projection replay")
  require "independent moved projection on Keep reaches renamed recursion and rejects"
    (check bytes move.consumerRow mc mw && mc.outcome == .rejectedK2 &&
      (bytes.extract mw.freshGraph.fieldSite.lo mw.freshGraph.fieldSite.hi == "tail".toUTF8) && mw.decisionInput.returns.length == 1 &&
      mw.blocked.isSome && mw.release.extraWrites.isEmpty)
  let (_,bad) ← load "keep-malformed-taken-default"
  require "independent taken RightLabel str default of ctor shape blocks ground release"
    ((projectionAt bad >>= fun p => produce bad p).isNone &&
      (I124.run bad bad.consumerRow).isNone)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Test631

def main := Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Test631.run
