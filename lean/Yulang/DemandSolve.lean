import Yulang.DemandPlan

/-!
# Solving a factored residual

Finite alternatives are local. An unrestricted choice is tested against
a supplied pool. A positive answer is conclusive, but exhausting the
pool does not refute a typing. The solver keeps unresolved factors
separate so that a later attempt skips already settled siblings.
-/

namespace Yulang.Demand

variable {C : Type}

/-- A finite pool is shared as a domain, never as a single assignment. -/
def Plan.trial (pool : List C) : Plan C → Bool
  | .no => false
  | .done t => t.isEmpty
  | .joint p q => p.trial pool && q.trial pool
  | .fork f => (f true).trial pool || (f false).trial pool
  | .need f => pool.any fun a => (f a).trial pool

def emptyEnv : Env C := fun _ _ => False

theorem covers_empty (t : Trace C) : Covers emptyEnv t ↔ t.isEmpty = true := by
  cases t with
  | nil => simp [Covers]
  | cons x xs => exact ⟨fun h => False.elim (h x (.head _)), by simp⟩

theorem Plan.trial_sound (pool : List C) (p : Plan C) :
    p.trial pool = true → p.Holds emptyEnv := by
  induction p with
  | no => simp [trial]
  | done => simp [trial, covers_empty]
  | joint p q ip iq =>
    rw [trial, Bool.and_eq_true, joint_iff]
    exact fun h => ⟨ip h.1, iq h.2⟩
  | fork f ih =>
    rw [trial, Bool.or_eq_true, fork_iff]
    exact Or.imp (ih true) (ih false)
  | need f ih =>
    rw [trial, List.any_eq_true, need_iff]
    exact fun ⟨a, _, ok⟩ => ⟨a, ih a ok⟩

/-- Every accepting derivation needs only finitely many computations.
The same pool works at all occurrences, and every extension still works. -/
theorem Plan.finite_support (p : Plan C) (h : p.Holds emptyEnv) :
    ∃ xs : List C, ∀ pool, xs ⊆ pool → p.trial pool = true := by
  induction p with
  | no => cases h
  | done t => exact ⟨[], fun _ _ => (covers_empty t).mp h⟩
  | joint p q ip iq =>
    obtain ⟨hp, hq⟩ := (joint_iff ..).mp h
    obtain ⟨xs, left⟩ := ip hp
    obtain ⟨ys, right⟩ := iq hq
    refine ⟨xs ++ ys, fun pool sub => ?_⟩
    rw [trial, Bool.and_eq_true]
    exact ⟨left pool (fun _ hx => sub (List.mem_append.mpr (.inl hx))),
      right pool (fun _ hy => sub (List.mem_append.mpr (.inr hy)))⟩
  | fork f ih =>
    rcases (fork_iff ..).mp h with ht | hf
    · obtain ⟨xs, ok⟩ := ih true ht
      exact ⟨xs, fun pool sub => by simp [trial, ok pool sub]⟩
    · obtain ⟨xs, ok⟩ := ih false hf
      exact ⟨xs, fun pool sub => by simp [trial, ok pool sub]⟩
  | need f ih =>
    obtain ⟨a, ha⟩ := (need_iff ..).mp h
    obtain ⟨xs, ok⟩ := ih a ha
    refine ⟨a :: xs, fun pool sub => ?_⟩
    rw [trial, List.any_eq_true]
    exact ⟨a, sub (.head _), ok pool (fun _ hx => sub (.tail _ hx))⟩

inductive Answer (C : Type) where
  | yes
  | no
  | pending (p : Plan C)

namespace Answer

def holds : Answer C → Prop
  | .yes => True
  | .no => False
  | .pending p => p.Holds emptyEnv

def joint (x : Answer C) (y : Unit → Answer C) : Answer C :=
  match x with
  | .no => .no
  | .yes => y ()
  | .pending p =>
    match y () with
    | .no => .no
    | .yes => .pending p
    | .pending q => .pending (.joint p q)

def either (x : Answer C) (y : Unit → Answer C) : Answer C :=
  match x with
  | .yes => .yes
  | .no => y ()
  | .pending p =>
    match y () with
    | .yes => .yes
    | .no => .pending p
    | .pending q => .pending (.fork fun b => if b then p else q)

@[simp] theorem joint_exact (x : Answer C) (y : Unit → Answer C) :
    (joint x y).holds ↔ x.holds ∧ (y ()).holds := by
  cases x <;> cases h : y () <;> simp [joint, h, holds]

@[simp] theorem either_exact (x : Answer C) (y : Unit → Answer C) :
    (either x y).holds ↔ x.holds ∨ (y ()).holds := by
  cases x <;> cases h : y () <;> simp [either, h, holds]

def decided : Answer C → Option Bool
  | .yes => some true
  | .no => some false
  | .pending _ => none

end Answer

def Plan.solve (pool : List C) : Plan C → Answer C
  | .no => .no
  | .done t => if t.isEmpty then .yes else .no
  | .joint p q => (p.solve pool).joint fun _ => q.solve pool
  | .fork f => ((f true).solve pool).either fun _ => (f false).solve pool
  | .need f => if (Plan.need f).trial pool then .yes else .pending (.need f)

theorem Plan.solve_exact (pool : List C) (p : Plan C) :
    (p.solve pool).holds ↔ p.Holds emptyEnv := by
  induction p with
  | no => rfl
  | done t => cases t <;> simp [solve, covers_empty, Answer.holds]
  | joint p q ip iq => rw [solve, Answer.joint_exact, ip, iq, joint_iff]
  | fork f ih => rw [solve, Answer.either_exact, ih, ih, fork_iff]
  | need f =>
    rw [solve]
    split
    · rename_i success
      exact iff_of_true trivial (trial_sound _ _ success)
    · rfl

/-- Solving all finite alternatives never calls a sibling for each of
the solutions of its neighbor. -/
theorem Plan.solve_yes (pool : List C) (p : Plan C) :
    p.solve pool = .yes ↔ p.trial pool = true := by
  induction p with
  | no => simp [solve, trial]
  | done t => cases t <;> simp [solve, trial]
  | joint p q ip iq =>
    rw [solve, trial, Bool.and_eq_true, ← ip, ← iq]
    cases p.solve pool <;> cases q.solve pool <;> simp [Answer.joint]
  | fork f ih =>
    rw [solve, trial, Bool.or_eq_true, ← ih, ← ih]
    cases (f true).solve pool <;> cases (f false).solve pool <;> simp [Answer.either]
  | need =>
    rw [solve]
    split <;> simp_all

end Yulang.Demand
