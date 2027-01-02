import Fresh.WordScalar

/- A checked binary body has one capture and one integer literal in source
   order. The Rust decoder and its invalidation flag supply the shape and
   stability hypotheses. The current register may have arbitrary precision. -/
namespace InlineInteger
open Fresh.Interval.UnionFlow Fresh.WordMachine

inductive Side where
  | left | right

def ordered (op : Op) (side : Side) (k n : Int) : Outcome :=
  match side with
  | .left => binary op (.num k) (.num n)
  | .right => binary op (.num n) (.num k)

def narrow (k : Int) : Option Int32 :=
  if -2^31 ≤ k ∧ k < 2^31 then some (Int32.ofInt k) else none

theorem narrow_exact (k : Int) (i : Int32) :
    narrow k = some i ↔ i.toInt = k := by
  unfold narrow
  split
  next h =>
    rw [Option.some.injEq, ← Int32.toInt_inj, Int32.toInt_ofInt_of_le h.1 h.2, eq_comm]
  next h =>
    constructor
    · intro e; contradiction
    · intro e; exact False.elim (h (e ▸ ⟨i.le_toInt, i.toInt_lt⟩))

def attempt (op : Op) (side : Side) (i : Int32) (n : Int) : Outcome :=
  if fits n then
    let a := Word.small i.toInt64
    let b := Word.small (Int64.ofInt n)
    match (match side with | .left => fast op a b | .right => fast op b a) with
    | some v => .ok (unpack v)
    | none => ordered op side i.toInt n
  else ordered op side i.toInt n

-- A failed word operation, including signed overflow, uses the original
-- operands. Neither branch evaluates an operation on a truncated integer.
theorem attempt_exact (op : Op) (side : Side) (i : Int32) (n : Int) :
    attempt op side i n = ordered op side i.toInt n := by
  simp only [attempt, fits, decide_eq_true_eq]
  split
  next h =>
    have back := Int64.toInt_ofInt_of_le h.1 h.2
    cases side <;> split
    all_goals first
      | rfl
      | next hit =>
        simpa only [unpack, Int32.toInt_toInt64, back, ordered] using (fast_exact hit).symm
  rfl

inductive Body where
  | checked (op : Op) (side : Side) (slot : Nat) (literal : Int)
  | other

-- Only a present, untagged integer is visible through read. All other
-- cases use the original evaluator on the current body.
variable (read : Nat → Option Int) (slow : Body → Outcome)

def reference (body : Body) : Outcome :=
  match body with
  | .checked op side slot k =>
    match read slot with
    | some n => ordered op side k n
    | none => slow body
  | .other => slow body

def prepared (now : Body) (invalid : Bool) (op : Op) (side : Side)
    (slot : Nat) (i : Int32) : Outcome :=
  if invalid then reference read slow now
  else match read slot with
    | some n => attempt op side i n
    | none => reference read slow now

theorem prepared_exact (old now : Body) (invalid : Bool) (op : Op) (side : Side)
    (slot : Nat) (k : Int) (i : Int32)
    (shape : old = .checked op side slot k) (decoded : narrow k = some i)
    (stable : invalid = false → now = old) :
    prepared read slow now invalid op side slot i = reference read slow now := by
  cases invalid with
  | true => rfl
  | false =>
    rw [stable rfl, shape]
    cases h : read slot <;>
      simp [prepared, reference, h, attempt_exact, (narrow_exact k i).mp decoded]

#print axioms narrow_exact
#print axioms attempt_exact
#print axioms prepared_exact
end InlineInteger
