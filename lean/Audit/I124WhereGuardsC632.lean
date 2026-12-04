import Yulang.GeneralDeclarativeI65I74SurfaceA2I124WhereProjectionGap632

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.MemberGap632

def require (name : String) (p : Bool) : IO Unit :=
  if p then IO.println ("PASS " ++ name) else throw (IO.userError ("FAIL " ++ name))

def main : IO Unit := do
  let tests := [
    ("single-projection",false,false,include_str "../../notes/design/i124-c632/fixtures/single-member-control.yu"),
    ("duplicate-projection",true,false,include_str "../../notes/design/i124-c632/fixtures/duplicate-projected-member.yu"),
    ("duplicate-named",true,true,include_str "../../notes/design/i124-c632/fixtures/duplicate-named-member.yu"),
    ("single-named",false,true,include_str "../../notes/design/i124-c632/fixtures/unique-named-member.yu")]
  for (label,dupe,named,text) in tests do
    let b := text.toUTF8
    let f := authored dupe named
    require (label ++ " exact-emission") (f.emit.toUTF8 == b)
    require (label ++ " frozen-and-reader-trial-returns-same-source")
      (decode2 b == some f && decodeTrial b == some f)
    let some (c,w) := runMulti f f.consumerRow | throw (IO.userError ("no wire " ++ label))
    let some r := w.reserved | throw (IO.userError ("no reservation " ++ label))
    require (label ++ " frozen-check-accepts-K2-with-holder-11")
      (checkMulti b f.consumerRow c w && c.outcome == .rejectedK2 &&
        r.holder == 11 && r.inputs == (child named).args)
    require (label ++ " actual-where-slot-0-while-caller-slot-1")
      (w.visits.any (fun seat => seat.whereReturns.any (fun t =>
          t.owner == 13 && t.ordinal == 0 && t.position == 0)) &&
        w.inputs.any (fun s => s.position == 1))
    require (label ++ " isolated-named-member-guard")
      (validateWhereUnique632 f (visitImpl named) (child named) == !(dupe && named))
    require (label ++ " isolated-projection-holder-guard")
      (readUniqueProjectedHolder632 f projection (visitImpl named) 0 ==
        (if dupe then none else some (child named,11)))
