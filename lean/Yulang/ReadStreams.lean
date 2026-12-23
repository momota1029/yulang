import Std

/-! The host hands out a finite sequence of nonempty chunks, followed by
    success or a deferred error. A successful read consumes input. Resuming
    a continuation uses the current table. The source of the chunks (gzip,
    a child process, buffering and validation) is outside this model. -/
namespace Yulang.ReadStreams

variable {α : Type}

abbrev Chunk (α : Type) := α × List α
abbrev Source (α : Type) := List (Chunk α) × Bool
abbrev Table (α : Type) := Nat → Option (Source α)

def read : Source α → Option (List α × Source α)
  | ([], true) => some ([], [], true)
  | ([], false) => none
  | ((x, xs) :: rest, ok) => some (x :: xs, rest, ok)

def put (t : Table α) (id : Nat) (s : Option (Source α)) : Table α :=
  fun i => if i = id then s else t i

def step (t : Table α) (id : Nat) : Option (List α × Table α) := do
  let s ← t id
  let (xs, s') ← read s
  return (xs, put t id (some s'))

theorem after_close (t : Table α) (id : Nat) :
    step (put t id none) id = none := by simp [step, put]

theorem frame (t : Table α) (id i : Nat) (h : i ≠ id) (s : Option (Source α)) :
    put t id s i = t i := by simp [put, h]

theorem eof_only (s next : Source α) :
    read s = some ([], next) ↔ s = ([], true) ∧ next = ([], true) := by
  rcases s with ⟨(_ | ⟨⟨x, xs⟩, rest⟩), (_ | _)⟩ <;> simp [read]
  exact eq_comm

-- A finite trace containing exactly the data reads, then a final EOF read.
inductive Drain : Source α → List α → Prop
  | done (s s') (e : read s = some ([], s')) : Drain s []
  | more (s s' x xs ys) (e : read s = some (x :: xs, s'))
      (rest : Drain s' ys) : Drain s ((x :: xs) ++ ys)

def unpack (chunks : List (Chunk α)) : List α :=
  chunks.flatMap fun c => c.1 :: c.2

theorem complete (chunks : List (Chunk α)) : Drain (chunks, true) (unpack chunks) := by
  induction chunks with
  | nil => exact .done _ ([], true) rfl
  | cons c cs ih =>
    rcases c with ⟨x, xs⟩
    exact .more _ _ x xs _ rfl ih

theorem drain_order {s : Source α} {ys : List α} (h : Drain s ys) :
    s.2 = true ∧ ys = unpack s.1 := by
  induction h with
  | done s s' e =>
    rw [((eof_only s s').mp e).1]
    exact ⟨rfl, rfl⟩
  | more s s' x xs ys e _ ih =>
    rcases s with ⟨(_ | ⟨⟨y, zs⟩, rest⟩), (_ | _)⟩ <;> simp [read] at e
    all_goals
      rcases e with ⟨⟨rfl, rfl⟩, rfl⟩
      simp_all [unpack]

theorem late_failure (chunks : List (Chunk α)) (ys : List α) :
    ¬ Drain (chunks, false) ys := by
  intro h
  cases (drain_order h).1

end Yulang.ReadStreams
