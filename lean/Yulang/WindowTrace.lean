import Std

/-! Finite history of one open window. A click enters the history only
after admission to the queue. A blocking read contributes a take when
its reply is ready. A nonblocking take may return none. Each hover event
carries the optional position returned by the host at that instant.
Frame numbers count completed waits, independent of wall time and paint callbacks.
The model assumes the order of these events and does not verify GPUI,
the VM, or the encoding of pictures and input. -/
namespace Yulang.WindowTrace

variable {Picture Point : Type}

inductive Event (Picture Point : Type) where
  | present (p : Picture)
  | arrive (p : Point)
  | take
  | hover (sample : Option Point)
  | nextFrame
  | repaint

structure State (Picture Point : Type) where
  picture : Option Picture
  pending : List Point
  frame : Nat
  /-- Click replies, including unsuccessful polls. -/
  replies : List (Option Point)

def step (s : State Picture Point) : Event Picture Point → State Picture Point
  | .present p => { s with picture := some p }
  | .arrive p => { s with pending := s.pending ++ [p] }
  | .take => { s with pending := s.pending.tail, replies := s.replies ++ [s.pending.head?] }
  | .hover _ => s
  | .nextFrame => { s with frame := s.frame + 1 }
  | .repaint => s

def Event.record : Event Picture Point → Bool
  | .repaint => false
  | _ => true

/-- Replaying only the recorded events gives every click reply, the
same unconsumed queue, the same frame and the same committed picture. -/
theorem replay (s : State Picture Point) (events : List (Event Picture Point)) :
    (events.filter Event.record).foldl step s = events.foldl step s := by
  induction events generalizing s with
  | nil => rfl
  | cons e rest ih => cases e <;> simp [List.filter_cons, Event.record, ih, step]

def Event.keepExceptHover : Event Picture Point → Bool
  | .hover _ => false
  | _ => true

/-- For a fixed history of other events, observing the cursor any number of
times preserves click replies, queued clicks, frame count and picture. -/
theorem erase_hover (s : State Picture Point) (events : List (Event Picture Point)) :
    (events.filter Event.keepExceptHover).foldl step s = events.foldl step s := by
  induction events generalizing s with
  | nil => rfl
  | cons e rest ih => cases e <;> simp [List.filter_cons, Event.keepExceptHover, ih, step]

def Event.commit : Event Picture Point → Option Picture
  | .present p => some p
  | _ => none

/-- A paint callback can read the most recent picture even if the
program has since waited for frames or consumed clicks. -/
theorem retained (s : State Picture Point) (events : List (Event Picture Point)) :
    (events.foldl step s).picture = (events.reverse.findSome? Event.commit).or s.picture := by
  induction events generalizing s with
  | nil => rfl
  | cons e rest ih =>
    rw [List.foldl_cons, ih, List.reverse_cons, List.findSome?_append]
    cases rest.reverse.findSome? Event.commit <;> cases e <;> rfl

def Event.click : Event Picture Point → Option Point
  | .arrive p => some p
  | _ => none

/-- Successful replies followed by pending clicks account for every
accepted click in order, including repeated clicks at the same point. -/
theorem fifo (s : State Picture Point) (events : List (Event Picture Point)) :
    let t := events.foldl step s
    t.replies.filterMap id ++ t.pending =
      s.replies.filterMap id ++ s.pending ++ events.filterMap Event.click := by
  induction events generalizing s with
  | nil => simp
  | cons e rest ih =>
    simp only [List.foldl_cons, ih]
    cases e <;> simp [List.filterMap_cons, step, Event.click, List.append_assoc]
    cases s.pending <;> simp

def Event.tick : Event Picture Point → Bool
  | .nextFrame => true
  | _ => false

theorem frame_count (s : State Picture Point) (events : List (Event Picture Point)) :
    (events.foldl step s).frame = s.frame + events.countP Event.tick := by
  induction events generalizing s with
  | nil => simp
  | cons e rest ih =>
    cases e <;> simp [ih, List.countP_cons, Event.tick, step] <;> omega

/-- One update count per frame, followed by the leftover milliseconds.
The caller supplies elapsed intervals, starting with zero on the first frame. -/
def gameClock (carry : Nat) : List Nat → List Nat × Nat
  | [] => ([], carry)
  | elapsed :: rest =>
    let budget := carry + min elapsed 50
    let later := gameClock (budget % 10) rest
    (budget / 10 :: later.1, later.2)

/-- Every admitted millisecond is accounted for by a 10 ms update or
the final carry. A single frame contributes at most five updates. -/
theorem game_clock (intervals : List Nat) (carry : Nat) (small : carry < 10) :
    let (counts, left) := gameClock carry intervals
    counts.sum * 10 + left = carry + (intervals.map (min · 50)).sum ∧
      left < 10 ∧ ∀ n ∈ counts, n ≤ 5 := by
  induction intervals generalizing carry with
  | nil => simp [gameClock, small]
  | cons elapsed rest ih =>
    have later := ih ((carry + min elapsed 50) % 10) (by omega)
    simp only [gameClock, List.map_cons, List.sum_cons, List.mem_cons] at *
    refine ⟨by omega, later.2.1, ?_⟩
    rintro n (rfl | member)
    · omega
    · exact later.2.2 n member

/-- One logical key between keyboard samples. A loss of focus supplies
the same level as a key-up event. Repeated levels produce no edge. -/
structure Key where
  held : Bool
  pressed : Bool
  released : Bool

def Key.change (s : Key) (down : Bool) : Key :=
  ⟨down, s.pressed || (!s.held && down), s.released || (s.held && !down)⟩

def Key.sample (s : Key) : Key × Key := (s, ⟨s.held, false, false⟩)

/-- A sample reports the last level and each direction of change seen
since the previous sample, even when the two endpoint levels agree.
Only the level carries over to the next interval. -/
theorem key_sample (s : Key) (levels : List Bool) :
    let (seen, next) := (levels.foldl Key.change s).sample
    let edges := (s.held :: levels).zip levels
    seen.held = levels.getLastD s.held ∧
    seen.pressed = (s.pressed || edges.contains (false, true)) ∧
    seen.released = (s.released || edges.contains (true, false)) ∧
    next = ⟨seen.held, false, false⟩ := by
  induction levels generalizing s with
  | nil => simp [Key.sample]
  | cons level rest ih =>
    obtain ⟨held, pressed, released⟩ := s
    specialize ih (Key.change ⟨held, pressed, released⟩ level)
    cases held <;> cases level <;>
      simpa [Key.change, Key.sample, List.getLast?_cons] using ih

theorem key_tap :
    ([true, false].foldl Key.change ⟨false, false, false⟩).sample =
      (⟨false, true, true⟩, ⟨false, false, false⟩) := rfl

end Yulang.WindowTrace
