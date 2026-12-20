import Yulang.FilteredColumns

/-! Pure numeric subexpressions of one row after operator resolution.
    Inputs name immutable columns or literals. The operation algebra
    fixes rounding and is not assumed associative or commutative. -/
namespace Yulang.RowExpression

inductive Bin where
  | add | sub | mul

inductive Expr (I : Type) where
  | input (i : I)
  | binary (op : Bin) (lhs rhs : Expr I)

inductive Instr (I : Type) where
  | load (i : I)
  | apply (op : Bin)

variable {I A : Type}

def eval (get : I → A) (f : Bin → A → A → A) : Expr I → A
  | .input i => get i
  | .binary op x y => f op (eval get f x) (eval get f y)

def emit : Expr I → List (Instr I) → List (Instr I)
  | .input i, k => .load i :: k
  | .binary op x y, k => emit x (emit y (.apply op :: k))

def run (get : I → A) (f : Bin → A → A → Option A) :
    List (Instr I) → List A → Option (List A)
  | [], s => some s
  | .load i :: k, s => run get f k (get i :: s)
  | .apply op :: k, y :: x :: s => (f op x y).bind fun z => run get f k (z :: s)
  | .apply _ :: _, _ => none

def total (f : Bin → A → A → A) (op : Bin) (x y : A) := some (f op x y)

theorem emit_eq (get : I → A) (f : Bin → A → A → A) (e : Expr I)
    (k : List (Instr I)) (s : List A) :
    run get (total f) (emit e k) s = run get (total f) k (eval get f e :: s) := by
  induction e generalizing k s with
  | input => rfl
  | binary op x y hx hy =>
    rw [emit, hx, hy, run]
    rfl

def integer : Bin → Int → Int → Int
  | .add => Int.add
  | .sub => Int.sub
  | .mul => Int.mul

def checked (op : Bin) (x y : Int64) :=
  ColumnSum.pack (integer op x.toInt y.toInt)

theorem checked_eq (op : Bin) (x y z : Int64) (h : checked op x y = some z) :
    z.toInt = integer op x.toInt y.toInt := by
  unfold checked ColumnSum.pack at h
  split at h
  next fits =>
    cases h
    exact Int64.toInt_ofInt_of_le fits.1 fits.2
  next => contradiction

-- Applies to arbitrary postfix code, including intermediate overflows.
theorem run_eq (get : I → Int64) (code : List (Instr I)) (s out : List Int64)
    (h : run get checked code s = some out) :
    run (fun i => (get i).toInt) (total integer) code (s.map Int64.toInt) =
      some (out.map Int64.toInt) := by
  induction code generalizing s with
  | nil => simp [run] at h; simp [h, run]
  | cons instr code ih =>
    cases instr with
    | load i => exact ih (get i :: s) h
    | apply op =>
      match s with
      | [] | [_] => simp [run] at h
      | y :: x :: rest =>
        rw [run] at h
        cases eq : checked op x y with
        | none => simp [eq] at h
        | some z =>
          rw [eq] at h
          have r := ih (z :: rest) h
          rw [List.map_cons, checked_eq op x y z eq] at r
          exact r

-- Only the current, pure expression needs reevaluation when a word
-- operation fails. No handler, accumulator or other row is replayed.
def evaluate (get : I → Int64) (code : List (Instr I)) : Option Int :=
  match run get checked code [] with
  | some [n] => some n.toInt
  | _ => (run (fun i => (get i).toInt) (total integer) code []).bind List.head?

theorem evaluate_eq (get : I → Int64) (e : Expr I) :
    evaluate get (emit e []) = some (eval (fun i => (get i).toInt) integer e) := by
  have h := emit_eq (fun i => (get i).toInt) integer e [] []
  rw [run] at h
  unfold evaluate
  split
  next n hn =>
    have r := run_eq get _ _ _ hn
    rw [List.map_nil, h] at r
    simp at r
    rw [r]
  next => rw [h]; rfl

end Yulang.RowExpression
