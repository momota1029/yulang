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

end Yulang.WindowTrace
