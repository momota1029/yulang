import Yulang.DemandSolve
import Yulang.DemandScatter

/-!
# Counting terminal visits before guessing types

Count only finite-choice search. Building constraints, decomposing a
type and testing subtyping are separate costs. In particular a cut that
must observe a whole trace can itself have many correlated alternatives.
-/

namespace Yulang.Demand.Plan

variable {C : Type}

/-- Terminals of the factorized plan, treating each suspended choice as one. -/
def terminals : Plan C → Nat
  | .joint p q => p.terminals + q.terminals
  | .fork f => (f true).terminals + (f false).terminals
  | _ => 1

/-- Size of a full distribution of independent finite alternatives, before
testing any of the atoms. A failed terminal still costs one visit. -/
def combinations : Plan C → Nat
  | .joint p q => p.combinations * q.combinations
  | .fork f => (f true).combinations + (f false).combinations
  | _ => 1

/-- Instrument the same short circuits as solve with an empty pool. -/
def survey : Plan C → Answer C × Nat
  | .no => (.no, 1)
  | .done t => (if t.isEmpty then .yes else .no, 1)
  | .need f => (.pending (.need f), 1)
  | .joint p q =>
    let (a, n) := p.survey
    match a with
    | .no => (.no, n)
    | _ =>
      let (b, m) := q.survey
      (a.joint (fun _ => b), n + m)
  | .fork f =>
    let (a, n) := (f true).survey
    match a with
    | .yes => (.yes, n)
    | _ =>
      let (b, m) := (f false).survey
      (a.either (fun _ => b), n + m)

theorem survey_exact (p : Plan C) :
    p.survey.1 = p.solve [] ∧ p.survey.2 ≤ p.terminals := by
  induction p with
  | no | done | need => exact ⟨rfl, Nat.le_refl _⟩
  | joint p q ip iq =>
    rw [survey, solve, terminals]
    rw [← ip.1, ← iq.1]
    generalize p.survey = left at *
    generalize q.survey = right at *
    rcases left with ⟨_ | _ | _, n⟩ <;> rcases right with ⟨b, m⟩ <;>
      exact ⟨rfl, by simp only at *; omega⟩
  | fork f ih =>
    have ip := ih true
    have iq := ih false
    rw [survey, solve, terminals]
    rw [← ip.1, ← iq.1]
    generalize (f true).survey = left at *
    generalize (f false).survey = right at *
    rcases left with ⟨_ | _ | _, n⟩ <;> rcases right with ⟨b, m⟩ <;>
      exact ⟨rfl, by simp only at *; omega⟩

private theorem gather_size (p : Plan C) (rest : Trace C × Plan C) :
    (p.gather rest).2.terminals ≤ p.terminals + rest.2.terminals := by
  induction p generalizing rest with
  | joint p q hp hq =>
    rw [gather, terminals]
    exact Nat.le_trans (hp (q.gather rest)) (by have := hq rest; omega)
  | _ => simp [gather, terminals]

theorem group_size (p : Plan C) : p.group.terminals ≤ p.terminals + 2 := by
  have h := gather_size p ([], .done [])
  unfold group
  dsimp only
  split <;> simp only [terminals] at * <;> omega

/-- A conservative cost for checking the supplier once at each terminal
of a body. Count even the empty uses where scatter can skip the check.
A need is suspended, so do not charge for a hypothetical witness. -/
def checks (k : List C → Plan C) : Plan C → Nat
  | .no | .need _ => 0
  | .done t => (k (localDemands t)).terminals
  | .joint p q => checks k p + checks k q
  | .fork f => checks k (f true) + checks k (f false)

theorem scatter_size (k : List C → Plan C) (required : Bool) (p : Plan C) :
    (scatter k required p).terminals ≤ p.terminals + p.checks k := by
  induction p generalizing required with
  | no | need => exact Nat.le_refl _
  | done t => simp only [scatter]; split <;> simp [terminals, checks]
  | joint p q hp hq =>
    simp only [scatter, terminals, checks]
    have := hp required
    have := hq false
    omega
  | fork f ih =>
    simp only [scatter, terminals, checks]
    have := ih true required
    have := ih false required
    omega

/-- Each use contributes additively even when choices mention the same
binding. This is a bound on visits, not on the costs of the tests. -/
theorem grouped_visits (k : List C → Plan C) (p : Plan C) :
    (scatter k true p.group).survey.2 ≤ p.terminals + 2 + p.group.checks k :=
  Nat.le_trans (survey_exact _).2 (Nat.le_trans (scatter_size ..) (Nat.add_le_add_right (group_size p) _))

/-- Finite structural decompositions require no guessing, including negative answers. -/
def finite : Plan C → Prop
  | .no | .done _ => True
  | .need _ => False
  | .joint p q => p.finite ∧ q.finite
  | .fork f => (f true).finite ∧ (f false).finite

theorem finite_decides (p : Plan C) (h : p.finite) :
    ∃ b, (p.solve []).decided = some b := by
  induction p with
  | no => exact ⟨false, rfl⟩
  | done t => cases t <;> simp [solve, Answer.decided]
  | need => contradiction
  | joint p q ip iq =>
    rw [finite] at h
    obtain ⟨a, ha⟩ := ip h.1
    obtain ⟨b, hb⟩ := iq h.2
    rw [solve]
    cases l : p.solve [] <;> cases r : q.solve [] <;>
      simp [l, r, Answer.joint, Answer.decided] at *
  | fork f ih =>
    rw [finite] at h
    obtain ⟨a, ha⟩ := ih true h.1
    obtain ⟨b, hb⟩ := ih false h.2
    rw [solve]
    cases l : (f true).solve [] <;> cases r : (f false).solve [] <;>
      simp [l, r, Answer.either, Answer.decided] at *

/-- An arbitrary two-way factor whose first option succeeds. A late failure
is reached once, independently of the number of preceding factors. -/
def repeatBeforeFailure (p : Plan C) : Nat → Plan C
  | 0 => .no
  | n + 1 => .joint p (repeatBeforeFailure p n)

theorem late_failure (p : Plan C) (n : Nat) (two : p.combinations = 2)
    (one : p.survey = (.yes, 1)) :
    (repeatBeforeFailure p n).combinations = 2 ^ n ∧
      (repeatBeforeFailure p n).survey = (.no, n + 1) := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    rw [repeatBeforeFailure, combinations, two, ih.1, survey, one, ih.2]
    simp [Answer.joint, Nat.pow_succ, Nat.mul_comm, Nat.add_comm]

end Yulang.Demand.Plan
