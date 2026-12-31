import Yulang.DemandDagScope
import Yulang.DemandDagKey

/-! # Immutable definitions for shared open computations

The index is only a hint. Reading a hit checks its fixed-depth key
against the actual earlier definition. Soundness only uses the
equations in the definition table.
-/
namespace Yulang.Demand.Interface.Dag

open SignedStructural
open Inference (Comp)

variable {d k : Nat} {K : Type}
local notation "M" => model d K
local notation "C" => Comp M
local notation "X" => Fin k ⊕ Nat
local notation "P" => Port (Fin k ⊕ Nat) d K

private def address (x : Fin k ⊕ Nat) : Nat :=
  match x with
  | .inl i => i.val
  | .inr j => k + j

scoped instance (k : Nat) : Ord (Fin k ⊕ Nat) := Ord.on inferInstance address

structure Arena (k d : Nat) (K : Type) where
  size : Nat := 0
  cells : Std.TreeMap Nat (Port (Fin k ⊕ Nat) d K) := ∅
  index : Std.TreeMap (Key (Fin k ⊕ Nat)) Nat := ∅

local notation "G" => Arena k d K

variable [DecidableEq K]
variable {v : (Fin k ⊕ Nat) → Comp (model d K)} {a b c : Arena k d K}

namespace Arena

def lookup (a : G) (i : Nat) := a.cells[i]?

def Fits (a : G) (v : X → C) : Prop :=
  ∀ i p, a.lookup i = some p → v (.inr i) = p.read v

def Extends (a b : G) : Prop :=
  a.size ≤ b.size ∧ ∀ i p, a.lookup i = some p → b.lookup i = some p

structure Valid (a : G) : Prop where
  before : ∀ i p, a.lookup i = some p → i < a.size ∧ Closed i p
  dense : ∀ i, i < a.size → ∃ p, a.lookup i = some p
  total : ∀ u : Fin k → C, ∃ v, a.Fits v ∧ (fun i => v (.inl i)) = u

def empty : G := {}

theorem valid_empty : (empty : G).Valid := by
  constructor
  · simp [lookup, empty]
  · simp [empty]
  · intro u
    exact ⟨Sum.elim u (fun _ => (.bottom, [])), by simp [Fits, lookup, empty], rfl⟩

omit [DecidableEq K] in
theorem Extends.refl (a : G) : a.Extends a := ⟨Nat.le_refl _, fun _ _ h => h⟩

omit [DecidableEq K] in
theorem Extends.trans (h : a.Extends b) (j : b.Extends c) : a.Extends c :=
  ⟨Nat.le_trans h.1 j.1, fun i p r => j.2 i p (h.2 i p r)⟩

theorem Extends.fits (h : a.Extends b) (j : b.Fits v) : a.Fits v :=
  fun i p r => j i p (h.2 i p r)

def push (a : G) (p : P) : G :=
  ⟨a.size + 1, a.cells.insert a.size p,
    match key p with
    | none => a.index
    | some j => a.index.insert j a.size⟩

omit [DecidableEq K] in
theorem push_lookup (a : G) (p : P) (i : Nat) :
    (a.push p).lookup i = if a.size = i then some p else a.lookup i := by
  simp only [lookup, push, Std.TreeMap.getElem?_insert, Std.compare_eq_iff_eq]

theorem Valid.extends_push (h : a.Valid) (p : P) : a.Extends (a.push p) := by
  refine ⟨Nat.le_succ _, fun i q get => ?_⟩
  rw [push_lookup, ite_eq_right (Nat.ne_of_gt (h.before i q get).1)]
  exact get

theorem Valid.push (h : a.Valid) {p : P} (hp : Closed a.size p) : (a.push p).Valid := by
  constructor
  · intro i q get
    rw [push_lookup] at get
    split at get
    · rename_i eq
      cases get
      subst i
      exact ⟨Nat.lt_succ_self _, hp⟩
    · have r := h.before i q get
      exact ⟨Nat.lt_succ_of_lt r.1, r.2⟩
  · intro i lt
    change i < a.size + 1 at lt
    rw [push_lookup]
    split
    · exact ⟨p, rfl⟩
    · exact h.dense i (by omega)
  · intro u
    obtain ⟨v, hv, rfl⟩ := h.total u
    let w : X → C := fun
      | .inl i => v (.inl i)
      | .inr i => if a.size = i then p.read v else v (.inr i)
    have same : Agree a.size v w :=
      ⟨fun _ => rfl, fun i lt => (ite_eq_right (Nat.ne_of_gt lt)).symm⟩
    refine ⟨w, ?_, rfl⟩
    intro i q get
    rw [push_lookup] at get
    split at get
    · rename_i eq
      subst i
      cases get
      simpa only [w, ite_true] using hp v w same
    · have ⟨lt, closed⟩ := h.before i q get
      exact (same.2 i lt).symm.trans ((hv i q get).trans (closed _ _ (same.weaken (Nat.le_of_lt lt))))

def find (a : G) (p : P) : Option Nat := do
  let j ← key p
  let i ← a.index[j]?
  let q ← a.lookup i
  if key q = some j then some i else none

omit [DecidableEq K] in
theorem find_ok {p : P} {i : Nat} (h : a.find p = some i) : a.lookup i = some p := by
  simp only [find, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨j, hp, l, _, q, found, eq⟩ := h
  split at eq <;> try contradiction
  rename_i hq
  cases eq
  rw [key_inj hp hq]
  exact found

end Arena
end Yulang.Demand.Interface.Dag
