import Yulang.OutputShare
import Yulang.SccScalarRead

namespace Yulang.ScalarShare

open UnifiedInference.SccProjection
open UnifiedInference.SccProjection.Region
open UnifiedInference.AssociatedBounds.OutputShare (Frontier)

/-! A fixed graph (including any capture cut), variable buckets and lower
bounds throughout one projection. Handles are opaque. Only their denotation
is specified here, independently of allocation and traversal order. -/

structure Arena (H : Type) where
  params : Nat → List Nat
  read : H → List Nat
  empty : H
  leaf : Nat → H
  join : H → H → H
  nil : read empty = []
  one : ∀ i, params i ≠ [] → read (leaf i) = params i
  both : ∀ x y k, k ∈ read (join x y) ↔ k ∈ read x ∨ k ∈ read y

variable {H : Type} [DecidableEq H] (a : Arena H) (b : Array Lower)

def Arena.term (i : Nat) : H := if a.params i = [] then a.empty else a.leaf i

def Arena.union (x y : H) : H :=
  if x = a.empty then y else if y = a.empty ∨ x = y then x else a.join x y

omit [DecidableEq H] in
theorem Arena.read_term (i : Nat) : a.read (a.term i) = a.params i := by
  unfold term
  split
  · next e => exact a.nil.trans e.symm
  · exact a.one _ ‹_›

theorem Arena.read_union (x y : H) (k : Nat) :
    k ∈ a.read (a.union x y) ↔ k ∈ a.read x ∨ k ∈ a.read y := by
  unfold union
  split
  · next e => simp [e, a.nil]
  · split
    · next e => rcases e with rfl | rfl <;> simp [a.nil]
    · exact a.both _ _ _

/-- Densely assigned buckets up to bit 63 and a symbolic union of all
remaining buckets. The assignment stays fixed while a batch is read. -/
def carries (table : Nat → List Nat) (word : UInt64) (tail : H) (k : Nat) : Prop :=
  (∃ i, word.toNat.testBit i = true ∧ k ∈ table i) ∨ k ∈ a.read tail

theorem carries_union (table : Nat → List Nat) (u v : UInt64) (x y : H) (k : Nat) :
    carries a table (u ||| v) (a.union x y) k ↔
      carries a table u x k ∨ carries a table v y k := by
  simp only [carries, UInt64.toNat_or, Nat.testBit_or, Bool.or_eq_true_iff,
    Arena.read_union, or_and_right, exists_or]
  exact or_or_or_comm ..

def scan (xs : List Nat) : H × Lower :=
  (xs.foldr (fun i h => a.union (a.term i) h) a.empty, readLower b xs)

def Correct (xs : List Nat) (s : H × Lower) : Prop :=
  (∀ k, k ∈ a.read s.1 ↔ ∃ i ∈ xs, k ∈ a.params i) ∧
  s.2.Normal ∧ (∀ t, s.2.Has t ↔ ∃ i ∈ xs, (lower b i).Has t)

theorem scan_correct (xs : List Nat) : Correct a b xs (scan a b xs) := by
  constructor
  · intro k
    simp only [scan]
    induction xs with
    | nil => simp [a.nil]
    | cons i xs ih => simp [Arena.read_union, Arena.read_term, ih]
  · suffices ∀ ys : List Nat, (readLower b ys.reverse).Normal ∧
        ∀ t, (readLower b ys.reverse).Has t ↔ ∃ i ∈ ys.reverse, (lower b i).Has t by
      simpa [scan] using this xs.reverse
    intro ys
    induction ys with
    | nil => simp [readLower, Lower.has_empty, Lower.normal_empty]
    | cons y ys ih =>
      simp only [List.reverse_cons, readLower, List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine ⟨Lower.normal_join .., fun t => ?_⟩
      rw [Lower.has_join, ← readLower, ih.2]
      simp [or_and_right, exists_or]


def reuse (fresh roots : List Nat) (saved : Nat → H × Lower) : H × Lower :=
  roots.foldr (fun i acc => (a.union (saved i).1 acc.1, (saved i).2.join acc.2))
    (scan a b fresh)

variable {g : Graph} {start : Nat} {fresh roots : List Nat} {saved : Nat → H × Lower}

theorem reuse_cache (cache : ∀ i ∈ roots, Correct a b (visit g i) (saved i))
    (front : Frontier g start fresh roots) (ok : Bounded g) (inside : start < g.size) :
    Correct a b (visit g start) (reuse a b fresh roots saved) := by
  suffices h : Correct a b (roots.flatMap (visit g) ++ fresh) (reuse a b fresh roots saved) by
    simpa only [Correct, front.cover ok inside] using h
  clear front
  induction roots with
  | nil => exact scan_correct _ _ _
  | cons i roots ih =>
    obtain ⟨left, rest⟩ := List.forall_mem_cons.mp cache
    obtain ⟨l, _, u⟩ := left
    obtain ⟨r, _, v⟩ := ih rest
    rw [List.flatMap_cons, List.append_assoc, reuse, List.foldr_cons, ← reuse]
    refine ⟨fun k => ?_, Lower.normal_join .., fun t => ?_⟩
    · simp only [Arena.read_union, l, r, List.mem_append, or_and_right, exists_or]
    · simp only [Lower.has_join, u, v, List.mem_append, or_and_right, exists_or]

private theorem compact_eq {xs ys : List Nat} (same : ∀ i, i ∈ xs ↔ i ∈ ys) :
    compactIds xs = compactIds ys := by
  have l := compactIds_ordered xs
  have r := compactIds_ordered ys
  apply List.Perm.eq_of_pairwise (fun x y _ _ a b => (Nat.lt_asymm a b).elim) l r
  apply (List.perm_ext_iff_of_nodup (l.imp Nat.ne_of_lt) (r.imp Nat.ne_of_lt)).mpr
  simpa only [compactIds_mem] using same

/-- Even overlapping regions give the same final sorted variable list
and the same concrete canonical lower bound as an ordinary traversal. -/
theorem reuse_exact (cache : ∀ i ∈ roots, Correct a b (visit g i) (saved i))
    (front : Frontier g start fresh roots) (ok : Bounded g) (inside : start < g.size) :
    let out := reuse a b fresh roots saved
    (compactIds (a.read out.1), out.2) =
      (compactIds ((visit g start).flatMap a.params), readLower b (visit g start)) := by
  obtain ⟨ids, n, tags⟩ := reuse_cache a b cache front ok inside
  obtain ⟨_, m, full⟩ := scan_correct a b (visit g start)
  exact Prod.ext (compact_eq fun k => (ids k).trans List.mem_flatMap.symm)
    (Lower.equal n m fun t => (tags t).trans (full t).symm)

end Yulang.ScalarShare
