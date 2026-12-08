import Yulang.I144PositiveChainC694

namespace Yulang.I144.C694
open Yulang.I142.C677 (Input Declarative)
open Yulang.I141.C675 (Resolved)
open C690.Fragment (Program)
open C693.GroundSchema.Plus

/-- This inspection is internal to the positive search. It has no effect on any
inference status and specifically does not use "untypable" for a miss. -/
inductive Outcome (i : Input s) where
  | witness (out : Positive i)
  | budgetStopped
  | catalogueMiss

def inspect (cut credit : Nat) (i : Input s) : Outcome i :=
  let raw := probeSearch cut credit i
  match raw.2 with
  | some p => .witness p
  | none => if raw.1 = 0 then .budgetStopped else .catalogueMiss

def Outcome.missed : Outcome i → Bool
  | .catalogueMiss => true
  | _ => false

def Outcome.stopped : Outcome i → Bool
  | .budgetStopped => true
  | _ => false

theorem inspect_miss_exact (cut credit : Nat) (i : Input s) :
    (inspect cut credit i).missed = true ↔
      (probeSearch cut credit i).2 = none ∧ 0 < (probeSearch cut credit i).1 := by
  unfold inspect
  cases h : (probeSearch cut credit i).2 with
  | some a => simp [Outcome.missed,h]
  | none =>
    by_cases z : (probeSearch cut credit i).1 = 0
    · simp [Outcome.missed,z,h]
    · simp [Outcome.missed,z,h,Nat.pos_of_ne_zero z]

theorem miss_means_no_more_in_catalogue (cut credit any : Nat) (i : Input s)
    (h : (inspect cut credit i).missed = true) :
    (probeSearch cut any i).2 = none := by
  obtain ⟨x,y⟩ := (inspect_miss_exact cut credit i).mp h
  exact searched_failure_persists_for_all_credit cut credit any i x y

namespace SearchControls

def leftRecord : Resolved 1 := .record 7 (.lit .int) (.record 4 (.lit .unit) .emptyRecord)
def rightRecord : Resolved 1 := .record 4 (.lit .bool) .emptyRecord
def branchField : Input 1 := ⟨[],[],.field 4 (.branch (.lit .bool) leftRecord rightRecord)⟩
def missingArm : Input 1 := ⟨[],[],.field 4 (.branch (.lit .bool) leftRecord .emptyRecord)⟩

def pairBranch : Input 1 := ⟨[],[],.branch (.lit .bool)
  (.fst (.pair (.lit .int) (.lit .bool))) (.snd (.pair (.lit .unit) (.lit .int)))⟩

theorem solved_extremal_view :
    ∃ p, runGroundSearch (n := 1) 2 4 (ExtremalControls.input 1) = .guarded (ExtremalControls.input 1) p := by
  rw [actual_search_entire_view]
  exact ExtremalControls.actual_new_plan

theorem solved_extremal_one_scheme :
    (runGroundSearch (n := 1) 2 4 (ExtremalControls.input 1)).plans.length = 1 := by
  obtain ⟨p,h⟩ := solved_extremal_view
  rw [h]
  rfl

theorem shared_variable_is_typed_but_retains_prior :
    (∃ out, Declarative (ExtremalControls.input 0) out) ∧
    ∀ cut credit, runGroundSearch (n := 1) cut credit (ExtremalControls.input 0) =
      C693.GroundSchema.run (ExtremalControls.program 0) := by
  refine ⟨⟨_,ExtremalControls.well_typed 0 ()⟩,?_⟩
  intro cut credit
  rw [actual_search_entire_view]
  exact ExtremalControls.shared_variable_retains_prior

theorem empty_budget_cannot_change_result (cut : Nat) (i : Input s) :
    runGroundSearch (n := n) cut 0 i = C693.GroundSchema.Plus.run (.ground i) :=
  actual_search_entire_view cut 0 i

end SearchControls
end Yulang.I144.C694
