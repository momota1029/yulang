import Fresh.UnionReturnRun
import Yulang.DeferredRegisters

/-! Updating an untagged payload after successful publication and logging.
    A different constructor or an opaque VM slot takes the full replacement. -/
namespace PayloadWrite
open Fresh Fresh.ScriptHandler Yulang.ResumerRegisters Yulang.DeferredRegisters
open Fresh.Interval.UnionFlow (Value)
open Fresh.Interval.UnionFlow.Returns (Datum)
variable {α : Type}

abbrev Slot (α : Type) := Sum Datum α

def replace (slot : Slot α) (v : Value) : Slot α :=
  match slot, v with
  | .inl (.scalar (.float _)), .float x => .inl (.scalar (.float x))
  | .inl (.scalar (.bit _)), .bit x => .inl (.scalar (.bit x))
  | _, _ => .inl (.scalar v)

theorem exact_value (slot : Slot α) (v : Value) :
    replace slot v = .inl (.scalar v) := by
  unfold replace
  split <;> rfl

def write (w : Span) (s : State (Slot α)) (i : Nat) (v : Value) : State (Slot α) :=
  ⟨fun j => if j = i then replace (s.live j) v else s.live j, record w s i⟩

theorem future {w : Span} {original : Cells (Slot α)} (s : State (Slot α))
    (ok : Valid w original s) (i : Nat) (v : Value) (events : List (Event (Slot α))) :
    run w (write w s i v) events = run w ⟨s.live, .dense (Snapshot.take w original)⟩
      (.write i (.inl (.scalar v)) :: events) := by
  rw [← run_exact s ok, run]
  simp only [write, step, exact_value, List.nil_append]

#print axioms exact_value
#print axioms future
end PayloadWrite
