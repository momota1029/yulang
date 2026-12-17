import Yulang.SccBuckets
import Yulang.SccCache

/-! Two uses of the same sparse reads.

* Boundary::scalar and Boundary::row sort collected input IDs and keep
  one copy of each. Repeated declarations may use the same name.
* Ports.eval builds ordered syntax and keeps multiplicity. Sort only
  the collected positions to recover that exact order. No algebraic
  laws about the syntax of union are needed. -/
namespace Yulang.UnifiedInference.SccProjection

namespace Region

variable {t : Trace}

private def sort (xs : List Nat) := xs.mergeSort (fun a b => decide (a ≤ b))

private theorem sorted (xs : List Nat) : (sort xs).Pairwise (· ≤ ·) := by
  have h := List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
    (by simp; intros; omega) (by simp; intros; omega) xs
  simpa [sort] using h

private theorem sort_perm (xs : List Nat) : (sort xs).Perm xs := List.mergeSort_perm ..

private def put (x : Nat) (xs : List Nat) := if xs.head? = some x then xs else x :: xs

private def unique (xs : List Nat) := xs.foldr put []

private theorem unique_mem (xs : List Nat) (i : Nat) : i ∈ unique xs ↔ i ∈ xs := by
  induction xs generalizing i with
  | nil => simp [unique]
  | cons x xs ih =>
    rw [unique, List.foldr_cons, ← unique, put]
    split
    · rename_i eq
      have mem : x ∈ xs := by
        apply (ih x).mp
        obtain ⟨ys, same⟩ := List.head?_eq_some_iff.mp eq
        rw [same]
        exact .head _
      rw [ih i, List.mem_cons]
      exact ⟨Or.inr, fun h => h.elim (fun same => same.symm ▸ mem) id⟩
    · simp [ih]

private theorem increasing {xs : List Nat} (order : xs.Pairwise (· ≤ ·)) :
    (unique xs).Pairwise (· < ·) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨small, next⟩ := List.pairwise_cons.mp order
    have rest := ih next
    have lower (j) (m : j ∈ unique xs) := small j ((unique_mem _ _).mp m)
    rw [unique, List.foldr_cons, ← unique, put]
    split
    · exact rest
    · rename_i ne
      refine List.pairwise_cons.mpr ⟨?_, rest⟩
      generalize unique xs = ys at *
      cases ys with
      | nil => simp
      | cons y ys =>
        have first := Nat.lt_of_le_of_ne (lower y (.head _)) (fun eq => ne (congrArg some eq.symm))
        intro j mem
        rcases List.mem_cons.mp mem with rfl | later
        · exact first
        · exact Nat.lt_trans first ((List.pairwise_cons.mp rest).1 _ later)

def compactIds (xs : List Nat) := unique (sort xs)

theorem compactIds_mem (xs : List Nat) (i : Nat) : i ∈ compactIds xs ↔ i ∈ xs :=
  (unique_mem _ i).trans (sort_perm xs).mem_iff

theorem compactIds_ordered (xs : List Nat) : (compactIds xs).Pairwise (· < ·) :=
  increasing (sorted xs)

theorem compactIds_perm {xs ys : List Nat} (p : xs.Perm ys) : compactIds xs = compactIds ys := by
  apply congrArg unique
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ a b => Nat.le_antisymm a b) (sorted xs) (sorted ys)
    ((sort_perm xs).trans (p.trans (sort_perm ys).symm))

/-- Output of the sort and deduplication stage for variable IDs and
open row origins. Visible operations still use the original row ID. -/
def ids (t : Trace) (entries : List (Nat × Nat)) : Fin t.before.size → List Nat :=
  let read := project t entries
  fun i => compactIds (read i)

theorem ids_ordered (t : Trace) (entries : List (Nat × Nat)) (i : Fin t.before.size) :
    (ids t entries i).Pairwise (· < ·) := increasing (sorted _)

theorem ids_mem (ok : t.accepts) {entries : List (Nat × Nat)}
    (live : Registered t entries) (i : Fin t.before.size) (x : Nat) :
    x ∈ ids t entries i ↔ ∃ s, (s, x) ∈ entries ∧ Path t.before i s :=
  (unique_mem _ _).trans ((sort_perm _).mem_iff.trans (mem_project ok live i x))

theorem ids_size (t : Trace) (entries : List (Nat × Nat)) (i : Fin t.before.size) :
    (ids t entries i).length ≤ (project t entries i).length :=
  List.Nodup.length_le_of_subset ((ids_ordered t entries i).imp Nat.ne_of_lt)
    (fun {_} mem => (sort_perm _).mem_iff.mp ((unique_mem _ _).mp mem))

def orderedSeeds (t : Trace) : Fin t.before.size → List Nat :=
  let positions := project t t.seeds.zipIdx
  let names := t.seeds.toArray
  fun i => (sort (positions i)).map fun k => names[k]?.getD 0

theorem indexed (t : Trace) : Registered t t.seeds.zipIdx := by
  intro e mem
  rw [← List.zipIdx_map_fst 0 t.seeds]
  exact List.mem_map.mpr ⟨e, mem, rfl⟩

private theorem recover (xs : List Nat) (p : Nat → Bool) :
    (((xs.zipIdx.filter (fun e => p e.1)).map Prod.snd).map
      (fun k => xs.toArray[k]?.getD 0)) = xs.filter p := by
  rw [List.map_map]
  calc
    _ = (xs.zipIdx.filter (fun e => p e.1)).map Prod.fst := by
      apply List.map_congr_left
      rintro ⟨x,k⟩ mem
      obtain ⟨_, lt, eq⟩ := List.mem_zipIdx (List.mem_filter.mp mem).1
      simp only [Nat.zero_add, Nat.sub_zero] at lt eq
      simp [lt, eq]
    _ = xs.filter p := by
      exact (List.filter_map (l := xs.zipIdx) (f := Prod.fst) (p := p)).symm.trans
        (congrArg (List.filter p) (List.zipIdx_map_fst 0 xs))

/-- All repetitions and the order in the caller's seed list are
recovered exactly, even for a trace that aliases unseeded vertices. -/
theorem ordered_exact (ok : t.accepts) (i : Fin t.before.size) :
    orderedSeeds t i = t.seeds.filter (reachable t.before i).contains := by
  let entries := t.seeds.zipIdx
  let kept := entries.filter fun e => (reachable t.before i).contains e.1
  have raw : (entries.map Prod.snd).Pairwise (· ≤ ·) := by
    apply List.pairwise_map.mpr
    apply List.pairwise_iff_getElem.mpr
    intro j k hj hk lt
    simp [entries, Nat.le_of_lt lt]
  have output : (kept.map Prod.snd).Pairwise (· ≤ ·) :=
    List.pairwise_map.mpr ((List.pairwise_map.mp raw).filter _)
  have perm := (sort_perm _).trans (project_perm ok (indexed t) i)
  have same := List.Perm.eq_of_pairwise (fun _ _ _ _ a b => Nat.le_antisymm a b)
    (sorted _) output perm
  dsimp only [orderedSeeds]
  rw [same]
  exact recover _ _

theorem table_eq (ok : t.accepts) (i : Fin t.before.size) :
    t.table[t.root i]? = some (orderedSeeds t i) := by
  rw [Trace.table_exact ok i, ordered_exact ok i]
  obtain ⟨_, done⟩ := search_total t.before i
  simp [Trace.supports, reachable, done]

end Region

open InfiniteOperationalCorrespondence (CoreType CoreComp)
open RecursiveRows (SetRow)

variable {n : Nat} {Key α : Type}

def Ports.onDemand (p : Ports α) (v : Nat → CoreType n Key)
    (r : Nat → SetRow n Key) : α → CoreComp n Key :=
  let values := Region.orderedSeeds p.values
  let rows := Region.orderedSeeds p.rows
  fun a =>
    ((values (p.valueAt a)).foldr
      (fun s k => StructuralBase.Ty.union (v s) k) StructuralBase.Ty.bottom,
      fun mark => ∃ s ∈ rows (p.rowAt a), r s mark)

theorem Ports.onDemand_eq {p : Ports α} (ok : p.Valid)
    (v : Nat → CoreType n Key) (r : Nat → SetRow n Key) :
    p.onDemand v r = p.shared v r := by
  funext a
  simp only [onDemand, shared, Trace.prepare, Array.getElem?_map,
    Region.table_eq ok.1, Region.table_eq ok.2]
  rfl

end Yulang.UnifiedInference.SccProjection
