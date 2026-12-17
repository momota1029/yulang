import Yulang.SccKosaraju
import Yulang.SccSweepWork

/-!
# Which bindings may be generalized?

A component containing an outstanding method must wait. Every
component that can call such a method must also wait. `Ready` gives
the specification without mentioning SCCs or an order of traversal.

The implementation starts with one boolean per component. Marking
outstanding methods is insensitive to their multiplicities. When a
component has an unsafe dependency its flag is cleared permanently.
-/
namespace Yulang.UnifiedInference.SccProjection.Publication

open Sweep (Group Next extend Schedule)

abbrev Slots := Nat → Nat

def Ready (g : Graph) (pending : List Nat) (i : Nat) :=
  ∀ j ∈ pending, ¬ Path g i j

def clean (slot : Slots) (pending : List Nat) (id : Nat) :=
  ∀ j ∈ pending, slot j ≠ id

def safe (a : Array Bool) (id : Nat) := a[id]?.getD false

def clear (a : Array Bool) (id : Nat) := a.setIfInBounds id false

def marks (n : Nat) (slot : Slots) (pending : List Nat) :=
  pending.foldl (fun a j => clear a (slot j)) (Array.replicate n true)

def test (g : Graph) (slot : Slots) (a : Array Bool) (xs : List Nat) :=
  xs.all fun i => (next g i).all fun j => safe a (slot j)

def advance (g : Graph) (slot : Slots) (a : Array Bool) (id : Nat) (xs : List Nat) :=
  if safe a id && !test g slot a xs then clear a id else a

def scan (g : Graph) (slot : Slots) : Array Bool → Nat → List (List Nat) → Array Bool
  | a,_,[] => a
  | a,id,xs::rest => scan g slot (advance g slot a id xs) (id+1) rest

def publish (g : Graph) (slot : Slots) (pending : List Nat) (rows : List (List Nat)) :=
  let a := marks rows.length slot pending
  if pending.isEmpty then a else scan g slot a 0 rows

variable {a : Array Bool} {n id i : Nat} {slot : Slots} {pending : List Nat} {g : Graph}

theorem clear_iff (a : Array Bool) (i j : Nat) :
    safe (clear a i) j ↔ safe a j ∧ i ≠ j := by
  by_cases eq : i = j
  · subst i
    by_cases inside : j < a.size <;> simp [safe,clear,inside]
  · simp [safe,clear,eq]

private theorem loop (a : Array Bool) (slot : Slots) (pending : List Nat) (id : Nat) :
    let b := pending.foldl (fun b j => clear b (slot j)) a
    b.size = a.size ∧ (safe b id ↔ safe a id ∧ clean slot pending id) := by
  induction pending generalizing a with
  | nil => simp [clean]
  | cons i rest ih =>
    rw [List.foldl_cons]
    obtain ⟨size,ok⟩ := ih (clear a (slot i))
    rw [clear_iff] at ok
    exact ⟨by simpa [clear] using size,by simpa [clean,and_assoc] using ok⟩

@[simp] theorem marks_size (n : Nat) (slot : Slots) (pending : List Nat) :
    (marks n slot pending).size = n := by
  simpa [marks] using (loop (Array.replicate n true) slot pending 0).1

theorem marks_iff (lt : id < n) :
    safe (marks n slot pending) id ↔ clean slot pending id := by
  simpa [marks,safe,lt] using (loop (Array.replicate n true) slot pending id).2

theorem unchanged (other : i ≠ id) (xs : List Nat) :
    safe (advance g slot a id xs) i = safe a i := by
  unfold advance
  split
  · exact Bool.eq_iff_iff.mpr (by simp [clear_iff,Ne.symm other])
  · rfl

@[simp] theorem advance_size (g : Graph) (slot : Slots) (a : Array Bool)
    (id : Nat) (xs : List Nat) :
    (advance g slot a id xs).size = a.size := by
  unfold advance; split <;> simp [clear]

theorem advance_iff (xs : List Nat) :
    safe (advance g slot a id xs) id ↔
    safe a id ∧ ∀ i ∈ xs, ∀ j ∈ next g i, safe a (slot j) := by
  have chk : test g slot a xs ↔ ∀ i ∈ xs, ∀ j ∈ next g i, safe a (slot j) := by
    simp [test]
  rw [← chk,advance]
  cases h : safe a id <;> cases e : test g slot a xs <;> simp [clear_iff,h]

@[simp] theorem scan_size (g : Graph) (slot : Slots) (a : Array Bool)
    (id : Nat) (rows : List (List Nat)) : (scan g slot a id rows).size = a.size := by
  induction rows generalizing a id with
  | nil => rfl
  | cons xs xss ih => rw [scan,ih,advance_size]

@[simp] theorem publish_size (g : Graph) (slot : Slots) (pending : List Nat)
    (rows : List (List Nat)) : (publish g slot pending rows).size = rows.length := by
  unfold publish; split <;> simp

end Yulang.UnifiedInference.SccProjection.Publication
