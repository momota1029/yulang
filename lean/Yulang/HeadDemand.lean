import Yulang.ModuleInterfaceCache

/-!
# Resolve the first required read before building a private graph

A prefix is a list of total local transformations. It cannot publish an
edge, report a diagnostic, stop early or choose a different first key.
After a hit the continuation may inspect arbitrary additional interfaces.
The work counter measures only the initial private transformations.
-/
namespace Yulang.ModuleInterfaceCache.HeadDemand

open Demand

variable {K V S A : Type}

inductive Outcome (K A : Type) where
  | wait (owner key : K)
  | finish (answer : A)

abbrev Query (K V A : Type) := Client K (Option V) (Outcome K A)

structure Job (K V S A : Type) where
  owner : K
  key : K
  initial : S
  steps : List (S → S)
  next : S → V → Query K V A

def build : List (S → S) → S → S × Nat
  | [], s => (s, 0)
  | f :: fs, s =>
    let (t, n) := build fs (f s)
    (t, n + 1)

theorem build_count (fs : List (S → S)) (s : S) :
    (build fs s).2 = fs.length := by
  induction fs generalizing s with
  | nil => rfl
  | cons f fs ih => simp [build, ih]

def observe (t : Table K V) (q : Query K V A) :=
  (eager t q, misses t q)

namespace Job

variable (p : Job K V S A)

def ask (state : S) : Query K V A :=
  .read p.key fun
    | none => .done (.wait p.owner p.key)
    | some value => p.next state value

def client := p.ask (build p.steps p.initial).1

def ordinary (t : Table K V) :=
  let (state, n) := build p.steps p.initial
  (observe t (p.ask state), n)

def early (t : Table K V) : (Outcome K A × List K) × Nat :=
  match t p.key with
  | none => ((.wait p.owner p.key, [p.key]), 0)
  | some value =>
    let (state, n) := build p.steps p.initial
    (observe t (p.next state value), n)

/-- Preserve both the answer and the full ordered list of missing reads. -/
theorem early_exact (t : Table K V) : (p.early t).1 = (p.ordinary t).1 := by
  cases h : t p.key <;> simp [ordinary, early, observe, ask, eager, misses, h]

theorem cost (t : Table K V) :
    (p.ordinary t).2 = p.steps.length ∧
    (p.early t).2 = if (t p.key).isSome then p.steps.length else 0 := by
  cases h : t p.key <;> simp [ordinary, early, h, build_count]

theorem absent (t : Table K V) (miss : t p.key = none) :
    p.early t = ((.wait p.owner p.key, [p.key]), 0) ∧
    p.ordinary t = ((.wait p.owner p.key, [p.key]), p.steps.length) := by
  simp [early, ordinary, observe, ask, eager, misses, miss, build_count]

variable [DecidableEq K]

theorem blocked (t : Table K V) (miss : t p.key = none) :
    (misses t p.client).foldl Missing.wait .clear = .blocked p.key := by
  simp [client, ask, misses, miss, Missing.wait]

/-- After a miss only publication of the direct key wakes this guard. -/
theorem asleep_iff (old new : Table K V) (miss : old p.key = none) :
    Missing.asleep new ((p.early old).1.2.foldl Missing.wait .clear) ↔
      new p.key = none := by
  rw [(p.absent old miss).1]
  rfl

/-- The existing suspension theorem also applies after a hit, including
optional reads and searches in the continuation. -/
theorem sleeping_exact (old new : Table K V)
    (published : ∀ k v, old k = some v → new k = some v)
    (guard : Missing.asleep new ((p.early old).1.2.foldl Missing.wait .clear)) :
    (p.early new).1.1 = (p.early old).1.1 := by
  rw [p.early_exact old] at guard
  rw [p.early_exact new, p.early_exact old]
  exact Demand.sleeping_exact old new p.client published guard

end Job

/-- Each pair describes one attempted declaration and its required head.
For a chain use the adjacent pairs of keys, including any repetitions.
The observations keep the direct edges even when the last key is absent. -/
theorem chain (jobs : List (Job K V S A)) (t : Table K V)
    (missing : ∀ p ∈ jobs, t p.key = none) :
    jobs.map (fun p => p.early t) =
        jobs.map (fun p => ((Outcome.wait p.owner p.key, [p.key]), 0)) ∧
    jobs.map (fun p => (p.ordinary t).1) =
        jobs.map (fun p => (p.early t).1) ∧
    (jobs.map fun p => (p.ordinary t).2).sum = (jobs.map fun p => p.steps.length).sum ∧
    (jobs.map fun p => (p.early t).2).sum = 0 := by
  induction jobs with
  | nil => simp
  | cons p ps ih =>
    have m := List.forall_mem_cons.mp missing
    obtain ⟨a, b, c, d⟩ := ih m.2
    obtain ⟨e, f⟩ := p.absent t m.1
    simp only [List.map_cons, List.sum_cons, a, b, c, d, e, f, Nat.zero_add, and_self]

end Yulang.ModuleInterfaceCache.HeadDemand
