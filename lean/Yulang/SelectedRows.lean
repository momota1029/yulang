import Yulang.OrderedLoops
import Yulang.FilteredColumns

/-! §5.8, §3c.1. A frozen, total predicate on row numbers represents
    the successes of a finite true-first search. A fold can revisit the
    predicate without storing those successes. The state can be a tuple,
    and the step need not be associative. -/
namespace Yulang.SelectedRows

open OrderedLoops FilteredColumns

variable {S : Type}

def selected (keep : Nat → Bool) (rows : List Nat) := answers keep id rows

theorem materialize_eq (keep : Nat → Bool) (rows : List Nat) :
    selected keep rows = rows.filter keep := by
  simp [selected, answers_eq]

theorem fold_eq (keep : Nat → Bool) (rows : List Nat) (update : S → Nat → S) (seed : S) :
    rows.foldl (step keep update) seed = (selected keep rows).foldl update seed := by
  rw [materialize_eq, filtered_eq]

-- Count and exclusive upper bound are all an indexed consumer needs.
def measure (m : Nat × Nat) (i : Nat) := (m.1 + 1, max m.2 (i + 1))

def summary (keep : Nat → Bool) (rows : List Nat) :=
  rows.foldl (step keep measure) (0, 0)

theorem measure_spec (rows : List Nat) (m : Nat × Nat) :
    (rows.foldl measure m).1 = m.1 + rows.length ∧
    m.2 ≤ (rows.foldl measure m).2 ∧
    ∀ i ∈ rows, i < (rows.foldl measure m).2 := by
  induction rows generalizing m with
  | nil => simp
  | cons i is ih =>
    obtain ⟨count, mono, inside⟩ := ih (measure m i)
    simp only [List.foldl_cons, List.length_cons, List.mem_cons]
    simp only [measure] at *
    refine ⟨by omega, by omega, ?_⟩
    intro j hj
    rcases hj with rfl | hj
    · omega
    · exact inside j hj

theorem summary_spec (keep : Nat → Bool) (rows : List Nat) :
    (summary keep rows).1 = (selected keep rows).length ∧
    ∀ i ∈ selected keep rows, i < (summary keep rows).2 := by
  unfold summary
  rw [fold_eq]
  have h := measure_spec (selected keep rows) (0, 0)
  exact ⟨by simpa using h.1, h.2.2⟩

end Yulang.SelectedRows
