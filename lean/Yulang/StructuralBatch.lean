import Yulang.StructuralBatchCost

/-!
# Executable simultaneous structural comparison

The recursion measure is a proof argument. The evaluator does not
precompute tree sizes or allocate an array of pairs. Stop on the
first failed or unsupported subproblem. Only the latter returns none.
-/

namespace Yulang.StructuralDecisions.Batch

open SignedStructural
variable {d : Nat} {K : Type u} [DecidableEq K]
local notation "T" => Ty d K
local notation "J" => Job d K

theorem one_lt (j p : J) (e : step j = .one p) : p.size < j.size :=
  step_progress j e (by intro b eq; cases eq)

theorem two_lt (j p q : J) (e : step j = .two p q) : p.size + q.size < j.size :=
  step_progress j e (by intro b eq; cases eq)

def solve (j : J) : Option Bool :=
  match _h : step j with
  | .stop b => b
  | .one p => solve p
  | .two p q => do
    if ← solve p then solve q else return false
termination_by j.size
decreasing_by
  all_goals first
    | apply one_lt; assumption
    | apply Nat.lt_of_le_of_lt (Nat.le_add_right ..); apply two_lt; assumption
    | apply Nat.lt_of_le_of_lt (Nat.le_add_left ..); apply two_lt; assumption

theorem solve_exact (j : J) {b : Bool} (hit : solve j = some b) : b = true ↔ j.holds := by
  have valid := step_valid j
  rw [solve.eq_def] at hit
  split at hit
  · rename_i a h
    rw [h, hit] at valid
    exact valid
  · rename_i p h
    rw [h] at valid
    exact (solve_exact p hit).trans valid
  · rename_i p q h
    rw [h] at valid
    obtain ⟨first, ok, tail⟩ := Option.bind_eq_some_iff.mp hit
    have key := solve_exact p ok
    apply Iff.trans _ (show p.holds ∧ q.holds ↔ j.holds from valid)
    cases first
    · cases tail
      exact iff_of_false Bool.false_ne_true (fun yes => Bool.false_ne_true (key.mpr yes.1))
    · exact (solve_exact q tail).trans (and_iff_right (key.mp rfl)).symm
termination_by j.size
decreasing_by
  all_goals first
    | apply one_lt; assumption
    | apply Nat.lt_of_le_of_lt (Nat.le_add_right ..); apply two_lt; assumption
    | apply Nat.lt_of_le_of_lt (Nat.le_add_left ..); apply two_lt; assumption

/-- An upper count, charging even the second child of a failing test.
Only this instrumented traversal computes visits. -/
def fullVisits (j : J) : Nat :=
  j.visits + match _h : step j with
    | .stop _ => 0
    | .one p => fullVisits p
    | .two p q => fullVisits p + fullVisits q
termination_by j.size
decreasing_by
  all_goals first
    | apply one_lt; assumption
    | apply Nat.lt_of_le_of_lt (Nat.le_add_right ..); apply two_lt; assumption
    | apply Nat.lt_of_le_of_lt (Nat.le_add_left ..); apply two_lt; assumption

theorem visits_le (j : J) : fullVisits j ≤ j.size := by
  apply Nat.le_trans _ (step_cost j)
  rw [fullVisits.eq_def]
  apply Nat.add_le_add_left
  split
  · exact Nat.zero_le _
  · rename_i p h
    rw [h]
    exact visits_le p
  · rename_i p q h
    rw [h]
    exact Nat.add_le_add (visits_le p) (visits_le q)
termination_by j.size
decreasing_by
  all_goals first
    | apply one_lt; assumption
    | apply Nat.lt_of_le_of_lt (Nat.le_add_right ..); apply two_lt; assumption
    | apply Nat.lt_of_le_of_lt (Nat.le_add_left ..); apply two_lt; assumption

def tryCheck (a b : T) : Option Bool := solve ⟨[a], [b]⟩

theorem tryCheck_exact {a b : T} {ans : Bool} (hit : tryCheck a b = some ans) :
    ans = true ↔ Subtype a b := by
  simpa only [Job.holds, Cross, List.forall_mem_singleton] using
    (solve_exact ⟨[a], [b]⟩ hit)

theorem visits_pair (a b : T) : fullVisits ⟨[a], [b]⟩ ≤ nodes a + nodes b := by
  simpa [Job.size, weight] using (visits_le ⟨[a], [b]⟩)

end Yulang.StructuralDecisions.Batch
