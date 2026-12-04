import Yulang.GeneralDeclarativeI65I74SurfaceA2I124MultiGoal631
set_option maxRecDepth 24000
set_option maxHeartbeats 32000000

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi

/-- An isolated repair trial, not a replacement of the frozen reader.
Consume only the first field separator at the current recursive level. -/
private def readFirstFieldAux : Nat → String → Option Pat
  | 0,_ => none
  | fuel+1,s => do
    if s.startsWith "(list " then
      return .list (← readFirstFieldAux fuel (← unframe s "(list " ")"))
    else if s.startsWith "({" then
      let (n,v) ← splitFirst (← unframe s "({" "})") ": "
      return .record (← ident n) (← readFirstFieldAux fuel v)
    else if s.startsWith "'" then
      return .var (← ident (← unframe s "'" ""))
    else
      return .nominal (← ident s)

def readFirstFieldTrial (s : String) : Option Pat :=
  readFirstFieldAux (s.utf8ByteSize+1) s

theorem first_field_trial_reads_counterexample_pattern :
    let p := Pat.record "n" (.record "m" (.var "a"))
    readFirstFieldTrial p.emit = some p := by decide +kernel

theorem first_field_trial_preserves_top_shape :
    let p := Pat.list (.record "next" (.var "a"))
    readFirstFieldTrial p.emit = parsePat p.emit := by decide +kernel

theorem first_field_trial_does_not_accept_malformed_field :
    readFirstFieldTrial "({n: ({m: })})" = none := by decide +kernel

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
