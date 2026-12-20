import Std

/-! A stable function of a group key assigns a whole group to one side.
    The rows on a side keep their order, including repeated observations. -/
namespace Yulang.GroupHoldout

variable {Row Key S : Type}

def side (key : Row → Key) (test : Key → Bool) (want : Bool) (rows : List Row) :=
  rows.filter (fun r => test (key r) == want)

theorem separate (key : Row → Key) (test : Key → Bool) (rows : List Row)
    {a b : Row} (train : a ∈ side key test false rows)
    (held : b ∈ side key test true rows) : key a ≠ key b := by
  simp only [side, List.mem_filter, beq_iff_eq] at train held
  intro eq
  rw [eq, held.2] at train
  cases train.2

def visit (update : S → Row → S) (keep : Row → Bool) (s : S × Nat) (row : Row) :=
  if keep row then (update s.1 row, s.2) else (s.1, s.2 + 1)

theorem visit_eq (update : S → Row → S) (keep : Row → Bool)
    (rows : List Row) (seed : S) (n : Nat) :
    rows.foldl (visit update keep) (seed, n) =
      ((rows.filter keep).foldl update seed, n + (rows.filter (fun r => !keep r)).length) := by
  induction rows generalizing seed n with
  | nil => simp
  | cons r rs ih =>
    cases h : keep r <;> simp [visit, h, ih, Nat.add_assoc, Nat.add_comm]

end Yulang.GroupHoldout
