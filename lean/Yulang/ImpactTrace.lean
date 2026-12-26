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

private theorem simulate_append (w : World) (xs ys : List Input) :
    let a := simulate advance w xs
    let b := simulate advance a.1 ys
    simulate advance w (xs ++ ys) = (b.1, a.2 ++ b.2) := by
  induction xs generalizing w with
  | nil => simp [simulate]
  | cons x xs ih => simp [simulate, ih, List.append_assoc]

private theorem flatten_steps (w : World) (frames : List (List Input)) :
    simulate (simulate advance) w frames = simulate advance w frames.flatten := by
  induction frames generalizing w with
  | nil => rfl
  | cons xs rest ih => simp [simulate, ih, simulate_append]

/-- A frame may take any number of steps, including zero. Emitting its
ordered impacts together preserves the final state and the request log
of the individual ticks, provided their inputs agree in order. -/
theorem batching (s : State World Sound) (frames : List (Event (List Input)))
    (ticks : List (Event Input))
    (same : (frames.filterMap Event.input?).flatten = ticks.filterMap Event.input?) :
    frames.foldl (step (simulate advance) select) s = ticks.foldl (step advance select) s := by
  simp only [accounting, flatten_steps, same]

/-- Save the world and the recorded requests at the fork. Every candidate
starts from that snapshot, including repeated and empty suffixes. -/
def branches (s : State World Sound) (history : List (Event Input))
    (candidates : List (List (Event Input))) : List (State World Sound) :=
  let shared := history.foldl (step advance select) s
  candidates.map fun suffix => suffix.foldl (step advance select) shared

/-- The ordered branch results agree with independently simulating each
whole history and selecting its sounds from all impacts. This describes
recorded requests only. It assumes a pure transition for each tick. -/
theorem branches_replay (s : State World Sound) (history : List (Event Input))
    (candidates : List (List (Event Input))) :
    branches advance select s history candidates = candidates.map fun suffix =>
      let result := simulate advance s.world ((history ++ suffix).filterMap Event.input?)
      ⟨result.1, s.requests ++ result.2.filterMap select⟩ := by
  unfold branches
  apply List.map_congr_left
  intro suffix _
  rw [← List.foldl_append]
  exact accounting advance select s (history ++ suffix)

end Yulang.ImpactTrace
