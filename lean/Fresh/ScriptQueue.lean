import Fresh.LogicSplit

/-! Waiting continuations are immutable. The current computation is
    tried immediately. Only failure consumes the oldest pending shot.
    A forwarded request preserves the entire frontier for every caller. -/
namespace Fresh.ScriptQueue
open Effect Effect.Logic

structure Queue (α : Type) where
  front : List α := []
  rear : List α := []

namespace Queue
variable {α : Type}

def view (q : Queue α) := q.front ++ q.rear.reverse
def push (q : Queue α) (a : α) := {q with rear := a :: q.rear}

def pop (q : Queue α) : Option (α × Queue α) :=
  match q.front with
  | a::r => some (a, ⟨r,q.rear⟩)
  | [] => match q.rear.reverse with
    | [] => none
    | a::r => some (a, ⟨r,[]⟩)

theorem append (q : Queue α) (a : α) : (q.push a).view = q.view ++ [a] := by
  simp [view,push]

theorem oldest (q : Queue α) :
    q.view = match q.pop with
      | none => []
      | some (a,r) => a :: r.view := by
  cases q with
  | mk front rear =>
    cases front with
    | nil => simp only [pop,view,List.nil_append]; cases rear.reverse <;> simp
    | cons => rfl

-- A separate policy from once. The interrupted continuation remains
-- available while matching the pending queue. Only the nonempty branch
-- needs to enqueue it.
def rotate (q : Queue α) (current : α) : α × Queue α :=
  match q.pop with
  | none => (current, q)
  | some (next, rest) => (next, rest.push current)

theorem rotate_view (q : Queue α) (current : α) :
    (q.rotate current).1 :: (q.rotate current).2.view = q.view ++ [current] := by
  have h := oldest q
  unfold rotate
  cases e : q.pop with
  | none =>
    rw [e] at h
    simp [h]
  | some p =>
    obtain ⟨next, rest⟩ := p
    rw [e] at h
    simp [h, append]

-- Charge one unit per moved element. The bound is along a single
-- history. Different shots can each pay to reverse the same rear.
def moves (q : Queue α) := if q.front.isEmpty then q.rear.length else 0

theorem charge (q : Queue α) :
    q.moves + ((q.pop.map fun p => p.2.rear.length).getD 0) ≤ q.rear.length := by
  cases q with
  | mk front rear =>
    cases front with
    | nil => simp [pop,moves]; split <;> simp
    | cons => simp [pop,moves]

theorem credit (q : Queue α) (a : α) :
    (q.push a).rear.length = q.rear.length + 1 := rfl
end Queue

variable {n : Nat} {α : Type}
abbrev Waiting (n : Nat) (α : Type) := Queue (Unit → Trace n α)

-- Stop at a foreign request. This lets a caller reply zero, one or
-- several times, each time with the same immutable suspended work.
inductive Observation (n : Nat) (α : Type) where
  | done (value : Option α)
  | request (o : Mark n) (x : Nat) (resume : Nat → Trace n α) (rest : Tasks n α)

variable (s : Search n)

theorem weight (xs : Tasks n α) (a : Unit → Trace n α) :
    pending s (xs ++ [a]) = pending s xs + size s (a ()) := by
  induction xs with
  | nil => simp [pending]
  | cons _ _ ih => simp [pending,ih,Nat.add_assoc]

def once (t : Trace n α) (xs : Tasks n α) : Observation n α :=
  match t with
  | .ret a => .done (some a)
  | .ask o x k =>
    if o = s.pick then once (k 0) (xs ++ [fun (_ : Unit) => k 1])
    else if o = s.reject then
      match xs with
      | [] => .done none
      | a::r => once (a ()) r
    else .request o x k xs
termination_by size s t + pending s xs
decreasing_by
  · simp [size,weight, *]; omega
  · simp only [size,pending]; split <;> omega

def run (t : Trace n α) (q : Waiting n α) : Observation n α :=
  match t with
  | .ret a => .done (some a)
  | .ask o x k =>
    if o = s.pick then run (k 0) (q.push fun _ => k 1)
    else if o = s.reject then
      match _h : q.pop with
      | none => .done none
      | some (a,r) => run (a ()) r
    else .request o x k q.view
termination_by size s t + pending s q.view
decreasing_by
  · simp [size,Queue.append,weight, *]; omega
  · have e := q.oldest
    rw [_h] at e
    rw [e]
    simp only [size,pending]; split <;> omega

theorem exact (t : Trace n α) (q : Waiting n α) : run s t q = once s t q.view := by
  induction t, q using run.induct s with
  | case1 => rw [run,once.eq_def]
  | case2 q x k ih => rw [run, once.eq_def]; simp [ih, Queue.append]
  | case3 q x k h hn =>
    have e := q.oldest
    rw [h] at e
    rw [run,once.eq_def]
    simp [hn,e]
    split <;> simp_all
  | case4 q x k a r h hn ih =>
    have e := q.oldest
    rw [h] at e
    rw [run,once.eq_def]
    simp [hn,e]
    split <;> simp_all
  | case5 q o x k h g => rw [run,once.eq_def]; simp [h,g]
end Fresh.ScriptQueue
