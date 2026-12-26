import Std

/-! One tick supplies the input to a single pure physics step. The
application decides which impacts request a sound. This records requests
before mixing. It assumes the step and input sequence and makes no claim
about contact detection, the VM or playback on a device. -/
namespace Yulang.ImpactTrace

variable {World Input Impact Sound : Type}

inductive Event (Input : Type) where
  | tick (input : Input)
  | repaint

def Event.input? : Event Input → Option Input
  | .tick i => some i
  | .repaint => none

structure State (World Sound : Type) where
  world : World
  requests : List Sound

variable (advance : World → Input → World × List Impact) (select : Impact → Option Sound)

/-- Reference run without a window. Retain all impacts, even silent ones. -/
def simulate (world : World) : List Input → World × List Impact
  | [] => (world, [])
  | i :: rest =>
    let now := advance world i
    let later := simulate now.1 rest
    (later.1, now.2 ++ later.2)

private def emit (log : List Sound) (impact : Impact) : List Sound :=
  match select impact with
  | none => log
  | some request => log ++ [request]

def step (s : State World Sound) : Event Input → State World Sound
  | .tick i =>
    let now := advance s.world i
    ⟨now.1, now.2.foldl (emit select) s.requests⟩
  | .repaint => s

private theorem emit_all (log : List Sound) (impacts : List Impact) :
    impacts.foldl (emit select) log = log ++ impacts.filterMap select := by
  induction impacts generalizing log with
  | nil => simp
  | cons impact rest ih =>
    cases h : select impact <;> simp [ih, emit, h]

/-- Processing contacts as they occur gives the same world as the pure
run and emits exactly the selected requests in order, including repeats. -/
theorem accounting (s : State World Sound) (events : List (Event Input)) :
    let result := simulate advance s.world (events.filterMap Event.input?)
    events.foldl (step advance select) s =
      ⟨result.1, s.requests ++ result.2.filterMap select⟩ := by
  induction events generalizing s with
  | nil => simp [simulate]
  | cons e rest ih =>
    cases e <;> simp [List.filterMap_cons, Event.input?, ih, simulate, step,
      emit_all, List.filterMap_append, List.append_assoc]

/-- Repaints may be inserted or removed anywhere between ticks. -/
theorem replay (s : State World Sound) (a b : List (Event Input))
    (same : a.filterMap Event.input? = b.filterMap Event.input?) :
    a.foldl (step advance select) s = b.foldl (step advance select) s := by
  rw [accounting, accounting, same]

end Yulang.ImpactTrace
