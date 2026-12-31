import Yulang.StructuralBatchRegular

/-! # Linear structural exposure for every record-free polar comparison -/

namespace Yulang.StructuralDecisions.Batch

open SignedStructural
variable {d : Nat} {K : Type u}
local notation "T" => Ty d K
local notation "J" => Job d K
local notation "S" => Step d K

def Job.Regular (j : J) := All true j.left ∧ All false j.right

def Step.Regular : S → Prop
  | .stop b => b ≠ none
  | .one p => p.Regular
  | .two p q => p.Regular ∧ q.Regular

variable [DecidableEq K]

private theorem split_regular (a b : Shape d K) (ha : All true a.unpack)
    (hb : All false b.unpack) {xs ys : List T} (l : xs.all (simple true) = true)
    (r : ys.all (simple false) = true) :
    (settle xs ys (splitHeads a b)).Regular := by
  rw [splitHeads.eq_def]
  split
  · simp [settle, Step.Regular]
  · obtain ⟨x,y⟩ := all_pair ha
    obtain ⟨u,v⟩ := all_pair hb
    exact ⟨⟨x,u⟩,⟨y,v⟩⟩
  · split
    · exact ⟨all_tag ha, all_tag hb⟩
    · simp [settle, Step.Regular, l, r]
  · split
    · obtain ⟨x,y⟩ := all_arrow ha
      obtain ⟨u,v⟩ := all_arrow hb
      exact ⟨⟨u,x⟩,⟨y,v⟩⟩
    · simp [settle, Step.Regular]
  · simp [settle, Step.Regular, l, r]

theorem Job.Regular.step_regular {j : J} (h : j.Regular) : (step j).Regular := by
  obtain ⟨a, l⟩ := all_front h.1
  obtain ⟨b, r⟩ := all_front h.2
  unfold step
  dsimp only
  split
  · simp [Step.Regular]
  · unfold inspect
    split
    · rename_i p q hp hq
      rw [← shape_exact hp] at a
      rw [← shape_exact hq] at b
      exact split_regular p q a b l r
    · simp [settle, Step.Regular, l, r]

theorem solve_total (j : J) (h : j.Regular) : ∃ ans, solve j = some ans := by
  have closed := h.step_regular
  rw [solve.eq_def]
  split
  · rename_i b e
    rw [e] at closed
    cases b with
    | none => exact False.elim (closed rfl)
    | some => exact ⟨_, rfl⟩
  · rename_i p e
    rw [e] at closed
    exact solve_total p closed
  · rename_i p q e
    rw [e] at closed
    obtain ⟨b, left⟩ := solve_total p closed.1
    rw [left]
    cases b
    · exact ⟨false, rfl⟩
    · exact solve_total q closed.2
termination_by j.size
decreasing_by
  all_goals first
    | apply one_lt; assumption
    | apply Nat.lt_of_le_of_lt (Nat.le_add_right ..); apply two_lt; assumption
    | apply Nat.lt_of_le_of_lt (Nat.le_add_left ..); apply two_lt; assumption

theorem regular_bound {a b : T} (l : Regular true a) (r : Regular false b) :
    ∃ ans, tryCheck a b = some ans ∧ (ans = true ↔ Subtype a b) ∧
      fullVisits ⟨[a], [b]⟩ ≤ nodes a + nodes b := by
  obtain ⟨ans, hit⟩ := solve_total ⟨[a], [b]⟩
    (by simpa [Job.Regular, All] using And.intro l r)
  exact ⟨ans, hit, tryCheck_exact hit, visits_pair a b⟩

end Yulang.StructuralDecisions.Batch
