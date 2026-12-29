import Yulang.SequenceSources

/-!
# Shared sequence slots inside a product (§4.7b, §6.5)

A branch supplies zero or more fields. A tuple position includes the
arity, a record label is independent of the other fields, and an option
supplies one payload slot. Numeric record labels stand for interned names.
We check every row of source identifiers scheduled by the Rust traversal,
including that none of the shared rows were skipped. The order of rows
does not matter. Within a row the order and multiplicity are preserved.

The input consists of the supplied heads and their component ports at
one step of traversal. It does not establish those heads from syntax.
-/
namespace Yulang.SequenceSlots

inductive View where
  | other
  | payload (id : Nat)
  | tuple (fields : List (Nat × Nat))
  | record (fields : List (Nat × Nat))

inductive Slot where
  | payload
  | index (arity position : Nat)
  | field (label : Nat)
  deriving DecidableEq

def fields : View → List (Slot × Nat)
  | .other => []
  | .payload id => [(.payload,id)]
  | .tuple xs => xs.map fun (i,x) => (.index xs.length i,x)
  | .record xs => xs.map fun (k,x) => (.field k,x)

theorem tuple_iff (xs : List (Nat × Nat)) (n i x : Nat) :
    (.index n i,x) ∈ fields (.tuple xs) ↔ n = xs.length ∧ (i,x) ∈ xs := by
  simp only [fields,List.mem_map]
  constructor
  · rintro ⟨⟨j,y⟩,h,e⟩
    cases e
    exact ⟨rfl,h⟩
  · rintro ⟨rfl,h⟩
    exact ⟨(i,x),h,rfl⟩

theorem distinct_arities {xs ys : List (Nat × Nat)} (hne : xs.length ≠ ys.length)
    {key : Slot} {x y : Nat} (hx : (key,x) ∈ fields (.tuple xs))
    (hy : (key,y) ∈ fields (.tuple ys)) : False := by
  simp only [fields,List.mem_map] at hx
  obtain ⟨⟨_,_⟩,_,e⟩ := hx
  cases e
  exact hne ((tuple_iff ..).mp hy).1

theorem record_iff (xs : List (Nat × Nat)) (k x : Nat) :
    (.field k,x) ∈ fields (.record xs) ↔ (k,x) ∈ xs := by
  simp only [fields,List.mem_map]
  constructor
  · rintro ⟨⟨_,_⟩,h,e⟩
    cases e
    exact h
  · exact fun h => ⟨(k,x),h,rfl⟩

def Supplies (views : List View) (key : Slot) (x : Nat) :=
  ∃ v ∈ views, (key,x) ∈ fields v

def row (views : List View) (key : Slot) : List Nat :=
  ((views.flatMap fields).filter fun p => p.1 == key).map Prod.snd

theorem mem_row (views : List View) (key : Slot) (x : Nat) :
    x ∈ row views key ↔ Supplies views key x := by
  simp only [row,List.mem_map,List.mem_filter,beq_iff_eq,List.mem_flatMap,Supplies]
  constructor
  · rintro ⟨⟨k,y⟩,⟨h,e⟩,f⟩
    change k = key at e
    change y = x at f
    subst k y
    exact h
  · exact fun h => ⟨(key,x),⟨h,rfl⟩,rfl⟩

def rows (views : List View) : List (List Nat) :=
  ((views.flatMap fields).map fun p => row views p.1).filter fun r => 2 ≤ r.length

theorem mem_rows (views : List View) (xs : List Nat) :
    xs ∈ rows views ↔ 2 ≤ xs.length ∧ ∃ key, row views key = xs := by
  simp only [rows,List.mem_filter,List.mem_map,List.mem_flatMap,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨k,x⟩,_,e⟩,h⟩
    exact ⟨h,k,e⟩
  · rintro ⟨h,k,rfl⟩
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil (l := row views k) (by
      intro e
      simp [e] at h)
    exact ⟨⟨(k,x),(mem_row ..).mp hx,rfl⟩,h⟩

def check (views : List View) (scheduled : List (List Nat)) : Bool :=
  let expected := rows views
  expected.all scheduled.contains && scheduled.all expected.contains

theorem check_iff (views : List View) (scheduled : List (List Nat)) :
    check views scheduled = true ↔ ∀ xs, xs ∈ scheduled ↔
      2 ≤ xs.length ∧ ∃ key, row views key = xs := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,mem_rows]
  exact ⟨fun ⟨left,right⟩ xs => ⟨right xs,left xs⟩,
    fun h => ⟨fun xs => (h xs).mpr, fun xs => (h xs).mp⟩⟩

variable {views : List View} {scheduled : List (List Nat)} {key : Slot} {p q : Nat}

/-- Distinct inputs to the same position must be checked together. -/
theorem covered (ok : check views scheduled = true)
    (hp : Supplies views key p) (hq : Supplies views key q) (ne : p ≠ q) :
    ∃ xs ∈ scheduled, p ∈ xs ∧ q ∈ xs := by
  have a := (mem_row ..).mpr hp
  have b := (mem_row ..).mpr hq
  refine ⟨row views key, (check_iff ..).mp ok _ |>.mpr ⟨?_,key,rfl⟩,a,b⟩
  generalize row views key = xs at *
  match xs with
  | [] => contradiction
  | [x] =>
    simp only [List.mem_singleton] at a b
    exact (ne (a.trans b.symm)).elim
  | _ :: _ :: _ => simp

open SequenceSources (Edge Reached Accepts)
open SequenceBounds (Frame Source)
open CommonNominalCarrier (Equivalent Ty)

theorem reach {edges : List Edge} {xs : List Nat} {x : Nat}
    (hp : p ∈ xs) (h : Reached edges [p] x) : Reached edges xs x := by
  induction h with
  | start m =>
    simp only [List.mem_singleton] at m
    exact .start (m.symm ▸ hp)
  | step _ e ih => exact .step ih e

/-- The grouping and source reports together characterize the interval
test at every shared position. Identifying equal rows does not affect it.
Here the extra reads and demands are fixed for each row of ports. -/
theorem intervals_iff (ok : check views scheduled = true)
    {edges : List Edge} {heads : List Nat} (picked : List Nat → List Nat)
    (sources : ∀ xs ∈ scheduled, SequenceSources.check edges xs heads (picked xs) = true)
    (name : Nat) (fs : List Frame) (σ : Nat → Source)
    (reads : List Nat → List Source) (uses : List Nat → List Ty) :
    (∀ k, 2 ≤ (row views k).length →
      ∃ a, Accepts name fs σ (reads (row views k)) (uses (row views k))
        edges (row views k) heads a) ↔
    (∀ xs ∈ scheduled, CommonNominalCarrier.Subtype
      (SequenceBounds.lower ((picked xs).map σ) (reads xs))
      (SequenceBounds.upper ((picked xs).map σ) (uses xs))) := by
  constructor
  · intro all xs h
    apply (SequenceSources.interval_iff name fs σ _ _ (sources xs h)).mp
    obtain ⟨len,k,rfl⟩ := (check_iff ..).mp ok xs |>.mp h
    exact all k len
  · intro all k h
    have mem := (check_iff ..).mp ok (row views k) |>.mpr ⟨h,k,rfl⟩
    exact (SequenceSources.interval_iff name fs σ _ _ (sources _ mem)).mpr (all _ mem)

/-- Failure at one slot precludes a solution for all slots, even if
other slots admit unions and their uses are chosen independently. -/
theorem conflict (ok : check views scheduled = true)
    (hp : Supplies views key p) (hq : Supplies views key q) (ne : p ≠ q)
    {edges : List Edge} {heads : List Nat} {x y : Nat}
    (rx : Reached edges [p] x) (hx : x ∈ heads)
    (ry : Reached edges [q] y) (hy : y ∈ heads)
    (name : Nat) (fs : List Frame) (σ : Nat → Source)
    (reads : List Nat → List Source) (uses : List Nat → List Ty)
    (bad : ¬ Equivalent (σ x).2 (σ y).2) :
    ¬ ∀ xs ∈ scheduled, ∃ a, Accepts name fs σ (reads xs) (uses xs) edges xs heads a := by
  intro all
  obtain ⟨xs,h,px,qx⟩ := covered ok hp hq ne
  obtain ⟨a,fit⟩ := all xs h
  apply bad
  apply (SequenceBounds.fixed_pair_iff name fs (σ x) (σ y)).mp
  exact ⟨a, by simpa using And.intro (fit.1 x (reach px rx) hx) (fit.1 y (reach qx ry) hy),
    fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩

end Yulang.SequenceSlots
