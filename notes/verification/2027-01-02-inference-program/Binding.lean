import Std

/-!
A reduction stack after token classification and power lookup. The next
infix closes pending operators while its left power is weaker than their
right power. Prefix operators start operands without closing anything.
The trace records how many operators close before each push and at EOF.
For fixed operator and operand positions this determines the reductions.

Both adjacency queries are pure and stable. The declared-power comparison
is arbitrary and unchanged. The model assumes a fixed operator stream and
does not verify tokenization, diagnostics, the Rust parser or running time.
-/
namespace Yuami.Binding

inductive Op (Site Power : Type) where
  | pre (site : Site) (right : Power)
  | binary (site : Site) (left right : Power)

variable {Site Power α : Type}

def Op.right : Op Site Power → Power
  | .pre _ r | .binary _ _ r => r

variable (prev next : Site → Bool) (less : Power → Power → Bool)

def tight : Op Site Power → Bool
  | .pre s _ => next s
  | .binary s _ _ => prev s && next s

def pack (x : Op Site Power) := (x, tight prev next x)

def weaker (a b : Bool) (l r : Power) : Bool :=
  if a == b then less l r else b

def eager (incoming pending : Op Site Power × Bool) : Bool :=
  match incoming.1 with
  | .pre .. => false
  | .binary _ l _ => weaker less incoming.2 pending.2 l pending.1.right

def delayed (incoming pending : Op Site Power) : Bool :=
  match incoming with
  | .pre .. => false
  | .binary s l _ =>
    weaker less (prev s && next s) (tight prev next pending) l pending.right

/-- The predicate is consulted only for a nonempty pending stack. -/
def keep (close : α → α → Bool) (x : α) : List α → List α
  | [] => []
  | y :: ys => if close x y then keep close x ys else y :: ys

def trace (close : α → α → Bool) : List α → List α → List Nat
  | [], stack => [stack.length]
  | x :: xs, stack =>
    let tail := keep close x stack
    (stack.length - tail.length) :: trace close xs (x :: tail)

theorem keep_map (x : Op Site Power) (stack : List (Op Site Power)) :
    keep (eager less) (pack prev next x) (stack.map (pack prev next)) =
      (keep (delayed prev next less) x stack).map (pack prev next) := by
  induction stack with
  | nil => rfl
  | cons y ys ih =>
    have same : eager less (pack prev next x) (pack prev next y) =
        delayed prev next less x y := by cases x <;> rfl
    rw [List.map_cons, keep, keep, same]
    split
    · exact ih
    · rfl

private theorem packed_length (xs : List (Op Site Power)) :
    (xs.map (pack prev next)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem trace_eq (ops stack : List (Op Site Power)) :
    trace (eager less) (ops.map (pack prev next)) (stack.map (pack prev next)) =
      trace (delayed prev next less) ops stack := by
  induction ops generalizing stack with
  | nil => rw [List.map_nil, trace, trace, packed_length]
  | cons x xs ih =>
    rw [List.map_cons, trace, trace, keep_map]
    rw [packed_length, packed_length, ← List.map_cons, ih]

/-- One infix with a prefix on its right has no competing infix.
Neither adjacency function occurs in the reduced trace. -/
theorem no_competition (i p : Site) (l r q : Power) :
    trace (delayed prev next less) [.binary i l r, .pre p q] [] = [0, 0, 2] := by
  rfl

#print axioms keep_map
#print axioms trace_eq
#print axioms no_competition
end Yuami.Binding
