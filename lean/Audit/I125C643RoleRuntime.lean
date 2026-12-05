import Yulang.GeneralDeclarativeI65I74SurfaceA2I125RolePriority643

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123
open I125RolePriority643

def loadCase (name : String) (want : I124.Result) : IO Unit := do
  let b ← IO.FS.readBinFile ("../notes/design/i125-c643/fixtures/" ++ name)
  let some f := decodeTrial b | throw (IO.userError s!"decoding failed: {name}")
  let some (c,w) := run635 f f.consumerRow | throw (IO.userError s!"replay failed: {name}")
  let [a,d] := w.inputs | throw (IO.userError s!"actual input sites missing: {name}")
  unless check635 b f.consumerRow c w do
    throw (IO.userError s!"exact old-wire check failed: {name}")
  unless priorityRole f a d == some want do
    throw (IO.userError s!"role priority failed: {name}")
  unless (selectTier (none : Option Nat) (fun _ => priorityRole f a d)) == .second (some want) do
    throw (IO.userError s!"role stage lost: {name}")
  let c' := {c with election := if want == I124.Result.ambiguous then some (.kept 13) else some .ambiguous}
  if check635 b f.consumerRow c' w then
    throw (IO.userError s!"forged role result accepted: {name}")
  if check635 b f.producerRow c w then
    throw (IO.userError s!"another occurrence accepted: {name}")
  IO.println s!"PASS {name}: {repr want}; exact actual inputs and checked result, forged result and occurrence rejected"

def main : IO Unit := do
  loadCase "one-impl-two-role-names.yu" (.kept 13)
  loadCase "one-role-k2-other-role-safe.yu" .rejectedK2
  loadCase "same-role-k2-reordered.yu" .rejectedK2
  loadCase "two-roles-both-safe.yu" .ambiguous
