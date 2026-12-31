import Yulang.DemandDagDischarge
import Yulang.DemandDagArena

/-!
# A Fibonacci dependency graph and its unshared tree

Each register joins the preceding two outputs. Testing the final result
as an integer expands each defining port once. The first two inputs are
not registers, so the second input test can occur twice in the result.
This counts misses during discharge and atoms of the corresponding
unshared test, excluding lookup, allocation and comparison costs.
-/

namespace Yulang.Demand.Interface.Dag.Cost

open Inference (Comp)
open SignedStructural

abbrev Slot := Fin 2 ⊕ Nat

def slot : Nat → Slot
  | 0 => .inl 0
  | 1 => .inl 1
  | i + 2 => .inr i

variable {d : Nat} {K : Type}
local notation "P" => Port Slot d K
local notation "C" => Comp (model d K)
local notation "Q" => Circuit (Test (Fin 2) d K)

def Chain (lookup : Nat → Option P) (n : Nat) : Prop :=
  ∀ i < n, ∃ p, lookup i = some p ∧
    p.out = .join (.slot (slot (i + 1))) (.slot (slot i))

def query (j : Nat) : Circuit (Test Slot d K) := .atom (.value (slot j) (.base .int))

def result : Nat → Q
  | 0 => .atom (.value 1 (.base .int))
  | 1 => .both (.atom (.value 1 (.base .int))) (.atom (.value 0 (.base .int)))
  | _ + 2 => .both (.both (.atom (.value 1 (.base .int))) (.atom (.value 0 (.base .int))))
      (.atom (.value 1 (.base .int)))

def cache : Nat → Seen d K
  | 0 => .empty
  | n + 1 => (cache n).add n (.value (.base .int))

def tree : Nat → Output (Fin 2) d K
  | 0 => .slot 0
  | 1 => .slot 1
  | n + 2 => .join (tree (n + 1)) (tree n)

private def expanded : Nat → Q
  | 0 => .atom (.value 0 (.base .int))
  | 1 => .atom (.value 1 (.base .int))
  | n + 2 => .both (expanded (n + 1)) (expanded n)

variable [DecidableEq K]

private theorem step_right (lookup : Nat → Option P) (n : Nat) :
    walk (step lookup n) (query n) (cache n) =
      some ((match n with
        | 0 => .atom (.value 0 (.base .int))
        | 1 => .atom (.value 1 (.base .int))
        | _ + 2 => .yes), cache n, 0) := by
  match n with
  | 0 | 1 => rfl
  | n + 2 =>
    rw [query, walk, step, slot, route, visit, cache, cache]
    rw [ite_eq_left (Seen.has_mono (Seen.has_add ..))]

/-- Exact result and work of the implementation, with arbitrary effects
in the defining ports and no restrictions on unused table entries. -/
theorem discharge_chain (lookup : Nat → Option P) (n : Nat) (chain : Chain lookup n) :
    discharge lookup n (query (n + 1)) = some (result n, cache n, n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨p, get, shape⟩ := chain n (Nat.lt_succ_self _)
    have left := ih (fun i lt => chain i (Nat.lt_succ_of_lt lt))
    have projected : Need.project (.value (.base .int)) p =
        .both (query (n + 1)) (query n) := by
      rw [Need.project, shape]
      rfl
    unfold discharge at left ⊢
    rw [query, walk, slot, step, route, visit, Seen.has_empty]
    simp only [Bool.false_eq_true, ite_false, get, Option.bind_eq_bind, Option.bind_some,
      projected, walk, left, step_right lookup n]
    match n with
    | 0 | 1 | _ + 2 => rfl

omit [DecidableEq K] in
theorem result_size (n : Nat) :
    (result n : Q).nodeCount ≤ 5 ∧ (result n : Q).atomCount ≤ 3 := by
  match n with
  | 0 | 1 | _ + 2 => simp [result, Circuit.nodeCount, Circuit.atomCount]

private theorem tree_test (n : Nat) :
    (tree n : Output (Fin 2) d K).test (.base .int) = expanded n := by
  match n with
  | 0 | 1 => rfl
  | n + 2 =>
    change Circuit.conj ((tree (n + 1)).test (.base .int)) ((tree n).test (.base .int)) =
      (expanded (n + 2) : Q)
    rw [tree_test (n + 1), tree_test n]
    match n with
    | 0 | 1 | _ + 2 => rfl

omit [DecidableEq K] in
private theorem two (m : Nat) :
    2 ^ m ≤ (expanded (m * 2) : Q).atomCount ∧
    2 ^ m ≤ (expanded (m * 2 + 1) : Q).atomCount := by
  induction m with
  | zero => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | succ m ih =>
    rw [Nat.succ_mul, Nat.pow_succ]
    simp only [expanded, Circuit.atomCount]
    omega

/-- The unshared query doubles its number of tests at least every two ports. -/
theorem tree_lower (n : Nat) :
    2 ^ ((n + 1) / 2) ≤ ((tree (n + 1) : Output (Fin 2) d K).test (.base .int)).atomCount := by
  rw [tree_test]
  have h := two (d := d) (K := K) ((n + 1) / 2)
  rcases show n + 1 = (n + 1) / 2 * 2 ∨ n + 1 = (n + 1) / 2 * 2 + 1 by omega with he | ho
  · conv => rhs; rw [he]
    exact h.1
  · conv => rhs; rw [ho]
    exact h.2

/-- A table-consistent assignment reads the same value type from the tree
and the final slot. No constraint on the shape of any effect is used. -/
theorem tree_read (lookup : Nat → Option P) (n : Nat) (chain : Chain lookup n)
    (v : Slot → C) (fits : ∀ i p, lookup i = some p → v (.inr i) = p.read v) :
    (tree (n + 1) : Output (Fin 2) d K).read (fun i => v (.inl i)) = (v (slot (n + 1))).1 := by
  suffices (tree n : Output (Fin 2) d K).read (fun i => v (.inl i)) = (v (slot n)).1 ∧
      (tree (n + 1) : Output (Fin 2) d K).read (fun i => v (.inl i)) = (v (slot (n + 1))).1
      from this.2
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    obtain ⟨p, hp, shape⟩ := chain n (Nat.lt_succ_self _)
    obtain ⟨before, last⟩ := ih (fun i lt => chain i (Nat.lt_succ_of_lt lt))
    refine ⟨last, ?_⟩
    rw [tree, Output.read, before, last, show slot (n + 2) = .inr n from rfl, fits n p hp]
    change _ = p.out.read v
    rw [shape]
    rfl

/-- The two tests agree for every assignment of the two inputs. -/
theorem same_test (n : Nat) (v : Fin 2 → C) :
    ((tree (n + 1) : Output (Fin 2) d K).test (.base .int)).Holds (Test.Holds v) ↔
      (result n).Holds (Test.Holds v) := by
  rw [tree_test]
  suffices ∀ m, (expanded (m + 2)).Holds (Test.Holds v) ↔
      (expanded 1).Holds (Test.Holds v) ∧ (expanded 0).Holds (Test.Holds v) by
    match n with
    | 0 | 1 => exact Iff.rfl
    | n + 2 =>
      rw [this (n + 1)]
      exact ⟨fun h => ⟨h, h.1⟩, fun h => h.1⟩
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 => exact Iff.rfl
    | 1 =>
      exact ⟨fun h => h.1, fun h => ⟨h, h.1⟩⟩
    | m + 2 =>
      change (expanded (m + 1 + 2)).Holds (Test.Holds v) ∧
        (expanded (m + 2)).Holds (Test.Holds v) ↔ _
      rw [ih (m + 1) (by omega), ih m (by omega), and_self]

end Yulang.Demand.Interface.Dag.Cost
