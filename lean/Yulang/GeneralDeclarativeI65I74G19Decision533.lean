import Yulang.GeneralDeclarativeI65I74G10Goal524
import Yulang.GeneralDeclarativeI65I74RawStructuralCycle496

namespace Yulang.MergedChild533
open GeneralDeclarativeI65 (Request)
open GeneralDeclarativeI65.I72
open GeneralDeclarativeI65.I72.MergedAmbiguity522 (G09Epoch522)
open GeneralDeclarativeI65.I72.CandidateTape485 (PreElection485)

inductive Verdict533 where
  | rawRootK2
  | ambiguous (keys : List Nat)
  | mergedChildConflict
  | delegate
  deriving DecidableEq, Repr

/-- Local composition only. Missing signed/settled source evidence
is not a rejection. Output conflicts do not participate in head
classification, and do not overrule two distinct matched heads. -/
def originalDecision533 (raw : Bool) (epoch : G09Epoch522) (signed : Option PreElection485)
    (ordinals matched : List Nat) (waiting conflict : Bool) : Verdict533 :=
  if raw then .rawRootK2 else
  if epoch = .stableFileEnd ∧ signed = some (.allSafe ordinals) ∧ waiting = false then
    if 2 ≤ matched.eraseDups.length then .ambiguous matched.eraseDups
    else if matched.length = 1 ∧ conflict = true then .mergedChildConflict
    else .delegate
  else .delegate

theorem original_raw_refusal_precedes_every_merged_child_guard533
    (r : Bool) (e : G09Epoch522) (s : Option PreElection485) (os ms : List Nat) (w c : Bool) :
    originalDecision533 r e s os ms w c = .rawRootK2 ↔ r = true := by
  cases r
  · by_cases valid : e = .stableFileEnd ∧ s = some (.allSafe os) ∧ w = false <;>
      by_cases multi : 2 ≤ ms.eraseDups.length <;>
      by_cases single : ms.length = 1 ∧ c = true <;>
      simp [originalDecision533,valid,multi,single]
  · simp [originalDecision533]

theorem original_stable_ambiguity_is_exact_even_when_output_conflicts533
    (r : Bool) (e : G09Epoch522) (s : Option PreElection485) (os ms out : List Nat) (w c : Bool) :
    originalDecision533 r e s os ms w c = .ambiguous out ↔
      r = false ∧ e = .stableFileEnd ∧ s = some (.allSafe os) ∧ w = false ∧
      2 ≤ ms.eraseDups.length ∧ out = ms.eraseDups := by
  cases r
  · by_cases valid : e = .stableFileEnd ∧ s = some (.allSafe os) ∧ w = false
    · by_cases multi : 2 ≤ ms.eraseDups.length
      · simp [originalDecision533,valid,multi,eq_comm]
      · by_cases single : ms.length = 1 ∧ c = true <;>
          simp [originalDecision533,valid,multi,single]
    · have no : ¬ (e = .stableFileEnd ∧ s = some (.allSafe os) ∧ w = false ∧
          2 ≤ ms.eraseDups.length ∧ out = ms.eraseDups) :=
        fun h => valid ⟨h.1,h.2.1,h.2.2.1⟩
      simp [originalDecision533,valid,no]
  · simp [originalDecision533]

theorem singleton_head_and_exact_conflict_are_both_needed_for_merged_child_rejection533
    (r : Bool) (e : G09Epoch522) (s : Option PreElection485) (os ms : List Nat) (w c : Bool) :
    originalDecision533 r e s os ms w c = .mergedChildConflict ↔
      r = false ∧ e = .stableFileEnd ∧ s = some (.allSafe os) ∧ w = false ∧
      ms.length = 1 ∧ c = true := by
  have small : ms.length = 1 → ¬ 2 ≤ ms.eraseDups.length := by
    intro h
    cases ms with
    | nil => simp at h
    | cons x xs =>
      have tail : xs = [] := by simpa using h
      subst xs
      exact (by decide : ¬ 2 ≤ 1)
  cases r
  · by_cases valid : e = .stableFileEnd ∧ s = some (.allSafe os) ∧ w = false
    · by_cases multi : 2 ≤ ms.eraseDups.length
      · have notSingle : ms.length ≠ 1 := fun one => small one multi
        simp [originalDecision533,valid,multi,notSingle]
      · by_cases single : ms.length = 1 ∧ c = true <;>
          simp [originalDecision533,valid,multi,single]
    · have no : ¬ (e = .stableFileEnd ∧ s = some (.allSafe os) ∧ w = false ∧
          ms.length = 1 ∧ c = true) := fun h => valid ⟨h.1,h.2.1,h.2.2.1⟩
      simp [originalDecision533,valid,no]
  · simp [originalDecision533]

theorem exact_conflict_does_not_fill_a_missing_or_deferred_head_roster533
    (raw : Bool) (e : G09Epoch522) (s : Option PreElection485) (os ms : List Nat)
    (waiting : Bool) (missing : s = none ∨ waiting = true) :
    originalDecision533 raw e s os ms waiting true ≠ .mergedChildConflict := by
  intro h
  have ready := (singleton_head_and_exact_conflict_are_both_needed_for_merged_child_rejection533 ..).mp h
  rcases missing with a|a
  · rw [a] at ready; cases ready.2.2.1
  · rw [a] at ready; cases ready.2.2.2.1

end Yulang.MergedChild533
