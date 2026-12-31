import Std

/-!
The chosen edge of a scalar update contributes an integer offset followed
by an optional truncating quotient or remainder. The edge and offset may
vary with each row. Recognition of this form, correctness of the predicate,
bounds on the original intermediate expressions, and Rust lowering are
outside this model.
-/
namespace Yulang.ScalarTransfer

inductive Finish where
  | keep
  | quotient (d : Int64) (valid : d.toInt ≠ 0)
  | remainder (d : Int64) (valid : d.toInt ≠ 0)

def Finish.eval (f : Finish) (x : Int) : Int :=
  match f with
  | .keep => x
  | .quotient d _ => x.tdiv d.toInt
  | .remainder d _ => x.tmod d.toInt

def Finish.word (f : Finish) (x : Int64) : Int64 :=
  match f with
  | .keep => x
  | .quotient d _ => x / d
  | .remainder d _ => x % d

theorem Finish.bound (f : Finish) (x : Int) : (f.eval x).natAbs ≤ x.natAbs := by
  cases f with
  | keep => exact Nat.le_refl _
  | quotient d _ => exact Int.natAbs_tdiv_le_natAbs _ _
  | remainder d _ =>
    rw [eval, Int.natAbs_tmod]
    exact Nat.mod_le _ _

-- Strict magnitude excludes the signed minimum, hence also MIN / -1.
theorem Finish.exact (f : Finish) {x : Int} (safe : x.natAbs < 2^63) :
    (f.word (Int64.ofInt x)).toInt = f.eval x := by
  have input : (Int64.ofInt x).toInt = x :=
    Int64.toInt_ofInt_of_le (by omega) (by omega)
  have output := Nat.lt_of_le_of_lt (f.bound x) safe
  cases f with
  | keep => exact input
  | quotient d _ =>
    rw [word, Int64.toInt_div, input]
    simp only [eval] at output
    have h := Int64.toInt_ofInt_of_le (n := x.tdiv d.toInt) (by omega) (by omega)
    rw [Int64.toInt_ofInt] at h
    exact h
  | remainder d _ => rw [word, Int64.toInt_mod, input, eval]

structure Update where
  delta : Int
  finish : Finish

variable {Row : Type} {choose : Row → Update} {d peak : Nat}

def step (choose : Row → Update) (s : Int) (r : Row) : Int :=
  (choose r).finish.eval (s + (choose r).delta)

theorem growth (s : Int) {r : Row} (h : (choose r).delta.natAbs ≤ d) :
    (step choose s r).natAbs ≤ s.natAbs + d :=
  Nat.le_trans ((choose r).finish.bound _)
    (Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left h _))

-- The offset may belong to any original intermediate on the chosen edge.
theorem intermediate {rows pre : List Row} {seed offset : Int}
    (front : pre <+: rows) (shorter : pre.length < rows.length)
    (row : ∀ r ∈ rows, (choose r).delta.natAbs ≤ d) (within : offset.natAbs ≤ peak)
    (guard : seed.natAbs + (rows.length - 1) * d + peak < 2^63) :
    (pre.foldl (step choose) seed + offset).natAbs < 2^63 := by
  have bound (rs : List Row) (s : Int) (ok : ∀ r ∈ rs, (choose r).delta.natAbs ≤ d) :
      (rs.foldl (step choose) s).natAbs ≤ s.natAbs + rs.length * d := by
    induction rs generalizing s with
    | nil => simp
    | cons r rs ih =>
      rw [List.foldl_cons, List.length_cons, Nat.succ_mul]
      have tail := ih (step choose s r) (fun x h => ok x (List.mem_cons_of_mem r h))
      have head := growth s (ok r List.mem_cons_self)
      omega
  have acc := bound pre seed (fun r h => row r (front.mem h))
  have len := Nat.mul_le_mul_right d (show pre.length ≤ rows.length - 1 by omega)
  have add := Int.natAbs_add_le (pre.foldl (step choose) seed) offset
  omega

-- Only the selected update needs to agree. Its offset can itself have
-- wrapped in word arithmetic, provided its final word is correct.
theorem fold {rows : List Row} {seed : Int64}
    (run : Int64 → Row → Int64)
    (same : ∀ (s : Int64) r, r ∈ rows → s.toInt.natAbs + peak < 2^63 → run s r =
      (choose r).finish.word (s + Int64.ofInt (choose r).delta))
    (row : ∀ r ∈ rows, (choose r).delta.natAbs ≤ d) (last : d ≤ peak)
    (guard : seed.toInt.natAbs + (rows.length - 1) * d + peak < 2^63) :
    (rows.foldl run seed).toInt = rows.foldl (step choose) seed.toInt := by
  induction rows generalizing seed with
  | nil => rfl
  | cons r rs ih =>
    rw [List.length_cons, Nat.add_sub_cancel] at guard
    have h := row r List.mem_cons_self
    have exactStep : (run seed r).toInt = step choose seed.toInt r := by
      have add (v : Int) : seed + Int64.ofInt v = Int64.ofInt (seed.toInt + v) := by
        rw [Int64.ofInt_add, Int64.ofInt_toInt]
      rw [same _ _ List.mem_cons_self (by omega), add]
      exact Finish.exact _ (Nat.lt_of_le_of_lt (Int.natAbs_add_le _ _) (by omega))
    rw [List.foldl_cons, List.foldl_cons]
    cases rs with
    | nil => exact exactStep
    | cons b bs =>
      rw [ih (fun s x hx => same s x (List.mem_cons_of_mem _ hx))
        (fun x hx => row x (List.mem_cons_of_mem _ hx)), exactStep]
      rw [exactStep, List.length_cons, Nat.add_sub_cancel]
      rw [List.length_cons, Nat.succ_mul] at guard
      have head := growth seed.toInt h
      omega

#print axioms Finish.bound
#print axioms Finish.exact
#print axioms growth
#print axioms intermediate
#print axioms fold

end Yulang.ScalarTransfer
