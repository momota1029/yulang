import Yulang.GeneralDeclarativeI65I74SurfaceA2I124MultiGoal631

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.Runtime631

def req (n : String) (v : Bool) : IO Unit :=
  if v then IO.println ("PASS " ++ n) else throw (IO.userError ("FAIL " ++ n))

def load (n : String) : IO (ByteArray × Source2) := do
  let bytes ← IO.FS.readBinFile ("../multi-fixtures/" ++ n ++ ".yu")
  let some f := decode2 bytes | throw (IO.userError (n ++ " decode failed"))
  return (bytes,f)

def accepted (n : String) (out : Result) : IO (ByteArray × Source2 × NewReport × MultiWire) := do
  let (bytes,f) ← load n
  let some (c,w) := runMulti f f.consumerRow | throw (IO.userError (n ++ " missing result"))
  req n (c.outcome == out && checkMulti bytes f.consumerRow c w)
  return (bytes,f,c,w)

def run : IO Unit := do
  let (bytes,f,c,w) ← accepted "second-distinguishes" (.kept 12)
  let [u,v] := w.visits | throw (IO.userError "two examined heads required")
  req "only second written ordinary position distinguishes the heads"
    (u.visits.map VisitReceipt.test == [.captureOrMatch,.captureOrMatch] &&
     v.visits.map VisitReceipt.test == [.captureOrMatch,.miss])
  let [a,b] := w.inputs | throw (IO.userError "two actual argument sites required")
  req "position and ordered original argument bytes and distinct named endpoints"
    (a.position == 0 && b.position == 1 && a.actual != b.actual &&
      bytes.extract a.bytes.lo a.bytes.hi == "{n: loop prepared}".toUTF8 &&
      bytes.extract b.bytes.lo b.bytes.hi == "rose::one".toUTF8 &&
      w.positional.map (fun p => (p.position,p.origin,p.source.val,p.target.val)) ==
        [(0,a.bytes,0,1),(0,a.bytes,1,0),(1,b.bytes,2,3),(1,b.bytes,3,2)])
  req "reversed ordinary position wire and exchanged original spans rejected"
    (!checkMulti bytes f.consumerRow c {w with positional := w.positional.reverse} &&
     !checkMulti bytes f.consumerRow c {w with inputs := [{a with bytes := b.bytes},b]} &&
     !checkMulti bytes f.consumerRow c {w with inputs := [{a with actual := b.actual},b]})
  let _ ← accepted "cross-structural-nominal-tie" .ambiguous
  let (bytes,f,c,w) ← accepted "second-position-k2" .rejectedK2
  let [_,b] := w.visits | throw (IO.userError "missing unsafe seat")
  let [_,t] := b.visits | throw (IO.userError "missing reached position")
  req "K2 is attached to the second original position and inner list path"
    (t.position == 1 && t.test == .reaches [0] w.freshGraph.actualItem &&
     bytes.extract t.argSite.lo t.argSite.hi == "[loop prepared]".toUTF8)
  let changed := {t with position := 0, endpoint := t.endpoint+1, test := .reaches [1] w.freshGraph.actualItem}
  req "forged return slot/path/endpoint and claimed selection rejected"
    (!checkMulti bytes f.consumerRow c {w with
      visits := w.visits.take 1 ++ [{b with visits := b.visits.take 1 ++ [changed]}]} &&
     !checkMulti bytes f.consumerRow {c with outcome := .kept 12} w)
  let (_,_,_,x) ← accepted "other-position-mismatch-first" (.kept 13)
  let (_,_,_,y) ← accepted "other-position-mismatch-last" (.kept 12)
  req "definite mismatch at another position removes that candidate in either order"
    (x.visits.any (fun s => !eligible s.visits && s.visits.any VisitReceipt.returning) &&
     y.visits.any (fun s => !eligible s.visits && s.visits.any VisitReceipt.returning))
  let (_,_,_,w) ← accepted "two-input-where-k2" .rejectedK2
  let some q := w.reserved | throw (IO.userError "missing multi-input where reservation")
  req "where has both written inputs and the distinct generated output only"
    (q.inputs == [.var "a",.nominal "rose"] && q.member == "out" &&
     q.generated != w.freshGraph.actualItem && w.release.extraWrites.isEmpty)
  for n in ["swapped-head","output-is-not-input","head-arity-mismatch","paterson-size",
    "paterson-count","output-only-used-as-input"] do
    let (_,f) ← load n
    req (n ++ " not accepted in this slice") ((runMulti f f.consumerRow).isNone)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.Runtime631

def main := Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.Runtime631.run
