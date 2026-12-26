import Fresh.ScriptQueue

/-! §8.5. A cooperative handler saves continuations of the same
    operation. Only the immediate call of a fork receives true.
    Observe the current value and the pending FIFO as a single list. -/
namespace Fresh.ScriptQueue.Task

variable {α : Type}
abbrev Pending (α : Type) := Queue (Bool → α)

def ready (q : Pending α) : List α := q.view.map (fun k => k false)

def fork (q : Pending α) (k : Bool → α) : α × Pending α := (k true, q.push k)

def pause (q : Pending α) (k : Bool → α) : α × Pending α :=
  let (next, pending) := q.rotate k
  (next false, pending)

def finish (q : Pending α) : Option (α × Pending α) :=
  q.pop.map (fun p => (p.1 false, p.2))

theorem fork_order (q : Pending α) (k : Bool → α) :
    (fork q k).1 :: ready (fork q k).2 = k true :: (ready q ++ [k false]) := by
  simp [fork, ready, Queue.append]

theorem pause_order (q : Pending α) (k : Bool → α) :
    (pause q k).1 :: ready (pause q k).2 = ready q ++ [k false] := by
  have h := congrArg (List.map (fun f : Bool → α => f false)) (Queue.rotate_view q k)
  simpa [pause, ready] using h

theorem finish_order (q : Pending α) :
    ready q = match finish q with
      | none => []
      | some (next, rest) => next :: ready rest := by
  unfold finish
  have h := Queue.oldest q
  cases e : q.pop with
  | none =>
    rw [e] at h
    simp [ready, h]
  | some pair =>
    obtain ⟨next, rest⟩ := pair
    rw [e] at h
    simp [ready, h]

end Fresh.ScriptQueue.Task
