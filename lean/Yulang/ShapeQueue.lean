/-! Shape unification starts with a fixed list of equations. Each successful
merge may generate further equations, in order. A failure stops the pass.
The state includes any observable choices of representatives and diagnostics.

The first list can be a read-only iterator over the original flow edges or
a filtered subsequence. Only generated equations need a separate FIFO.
This lemma concerns queue order, not the correctness of the merge itself. -/
namespace Yulang.ShapeQueue

variable {State Equation : Type}
  (merge : State → Equation → Option (State × List Equation))

/-- Process a single FIFO, observing up to the supplied number of steps.
The residual queue is part of the observation. -/
def queued : Nat → State → List Equation → Option (State × List Equation)
  | 0, state, pending => some (state, pending)
  | _ + 1, state, [] => some (state, [])
  | n + 1, state, eq :: rest =>
    match merge state eq with
    | none => none
    | some (next, children) => queued n next (rest ++ children)

/-- Consume the read-only prefix before draining the generated equations. -/
def streamed : Nat → State → List Equation → List Equation → Option (State × List Equation)
  | 0, state, initial, generated => some (state, initial ++ generated)
  | n + 1, state, [], generated => queued merge (n + 1) state generated
  | n + 1, state, eq :: rest, generated =>
    match merge state eq with
    | none => none
    | some (next, children) => streamed n next rest (generated ++ children)

private theorem order (xs ys zs : List Equation) :
    xs ++ (ys ++ zs) = (xs ++ ys) ++ zs := by
  induction xs with
  | nil => rfl
  | cons x _ ih => exact congrArg (List.cons x) ih

theorem equivalent (n : Nat) (state : State) (initial generated : List Equation) :
    streamed merge n state initial generated = queued merge n state (initial ++ generated) := by
  induction n generalizing state initial generated with
  | zero => rfl
  | succ n ih =>
    cases initial with
    | nil => rfl
    | cons eq rest =>
      simp only [streamed, List.cons_append, queued]
      cases merge state eq with
      | none => rfl
      | some result =>
        rcases result with ⟨next, children⟩
        exact (ih next rest (generated ++ children)).trans
          (congrArg (queued merge n next) (order rest generated children))

end Yulang.ShapeQueue
