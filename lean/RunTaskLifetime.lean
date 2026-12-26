import Fresh.TaskLifetime
import Lean.Data.Json

/-! Every event word of length at most five, including the empty word.
    Keep the event names in the oracle so that a mismatch is replayable. -/
namespace Fresh.TaskLifetime.Export
open Lean (Json toJson)

def label : Stage → String
  | .waiting => "waiting"
  | .ready => "ready"
  | .running => "running"
  | .stopping => "stopping"
  | .closed => "closed"

def events : List (String × Event) :=
  [("notify", .notify), ("stale", .stale), ("dispatch", .dispatch),
   ("finish", .finish), ("cancel", .cancel), ("checkpoint", .checkpoint), ("fail", .fail)]

def emit (word : List (String × Event)) : IO Unit := do
  let t := run .waiting (word.map Prod.snd)
  let parent : Scope := ⟨.accepting, [t.stage]⟩
  IO.println (Json.mkObj [
    ("events", toJson (word.map Prod.fst)),
    ("stage", toJson (label t.stage)),
    ("resumes", toJson t.resumes),
    ("writes", toJson t.writes),
    ("releases", toJson t.releases),
    ("drained", toJson parent.close.done),
    ("cancelled", toJson parent.close.cancel.done),
    ("exited", toJson parent.close.cancel.boundary.done)]).compress

def visit (word : List (String × Event)) : Nat → IO Unit
  | 0 => emit word.reverse
  | n+1 => do
    emit word.reverse
    for e in events do
      visit (e :: word) n

end Fresh.TaskLifetime.Export

def main : IO Unit := Fresh.TaskLifetime.Export.visit [] 5
