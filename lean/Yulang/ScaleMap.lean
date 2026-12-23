import Std

/-! The list fold starts with an empty output (`tail_eq` with `#[]`).
    A loop with a separately computed seed skips its first row (`seeded_eq`).
    Each pair records the coefficient the scalar body would read and
    the current element. The operator may round and need not commute. -/
namespace Yulang.ScaleMap

variable {A B : Type}

def product (mul : A → A → B) (left : Bool) (k x : A) : B :=
  if left then mul k x else mul x k

def step (mul : A → A → B) (left : Bool) (state : Bool × List B) (row : A × A) :=
  if state.1 then (false, state.2)
  else (false, state.2 ++ [product mul left row.1 row.2])

def push (mul : A → A → B) (left : Bool) (k : A) (out : Array B) (x : A) :=
  out.push (product mul left k x)

theorem tail_eq (mul : A → A → B) (left : Bool) (k : A) (rows : List (A × A))
    (stable : ∀ row ∈ rows, row.1 = k) (out : Array B) :
    rows.foldl (step mul left) (false, out.toList) =
      (false, ((rows.map Prod.snd).foldl (push mul left k) out).toList) := by
  induction rows generalizing out with
  | nil => rfl
  | cons row rows ih =>
    obtain ⟨head, tail⟩ := List.forall_mem_cons.mp stable
    rw [List.foldl_cons, List.map_cons, List.foldl_cons, ← ih tail]
    simp [step, push, head]

-- The first result is arbitrary. The fast path must neither recompute it
-- nor read a weight for the first element again.
theorem seeded_eq (mul : A → A → B) (left : Bool) (k : A) (seed : B)
    (first : A × A) (rows : List (A × A)) (stable : ∀ row ∈ rows, row.1 = k) :
    (first :: rows).foldl (step mul left) (true, [seed]) =
      (false, ((rows.map Prod.snd).foldl (push mul left k) #[seed]).toList) :=
  tail_eq mul left k rows stable #[seed]

end Yulang.ScaleMap
