import Yulang.ConeWork

/-!
# Structural alternatives through cached predecessor cones

Assign a bit to each product bucket, independently of the number of
alternative IDs in it. Unassigned ports must have empty buckets. The
graph, assignment and buckets are fixed throughout the cache lifetime.
-/
namespace Yulang.UnifiedInference.ProductSources

open SccProjection
open SccProjection.Region (visit)
open AssociatedBounds.OutputShare (Frontier reuse_any)

variable {w : Nat} {g : Graph} {s : Nat} {fresh exits : List Nat}

structure Index (w : Nat) where
  slot : Nat → Option (Fin w)
  table : Fin w → List Nat

variable (idx : Index w)

/-- A bit can even be shared when the two lists coincide. -/
def Faithful (buckets : Nat → List Nat) : Prop :=
  ∀ i, buckets i = (idx.slot i).elim [] idx.table

def seed (i : Nat) : BitVec w :=
  (idx.slot i).elim 0 fun k => BitVec.twoPow w k.val

def merge (f : Nat → BitVec w) (xs : List Nat) : BitVec w :=
  xs.foldr (fun i r => f i ||| r) 0

def summary (fresh exits : List Nat) (saved : Nat → BitVec w) : BitVec w :=
  merge saved exits ||| merge (seed idx) fresh

def Exact (g : Graph) (s : Nat) (word : BitVec w) : Prop :=
  ∀ k : Fin w, word.getLsbD k.val = true ↔ ∃ j ∈ visit g s, idx.slot j = some k

private theorem merge_bit (f : Nat → BitVec w) (xs : List Nat) (k : Fin w) :
    (merge f xs).getLsbD k.val = xs.any (fun i => (f i).getLsbD k.val) := by
  induction xs with
  | nil => simp [merge]
  | cons i xs ih => simp [merge] at ih ⊢; rw [ih]

private theorem seed_bit (k : Fin w) (i : Nat) :
    (seed idx i).getLsbD k.val = decide (idx.slot i = some k) := by
  cases h : idx.slot i with
  | none => simp [seed, h]
  | some j => simp [seed, h, Fin.ext_iff, eq_comm]

/-- Overlapping cached exits, duplicate contributions and cycles are allowed.
The resulting word can itself be used as a cached exit. -/
theorem summary_exact (front : Frontier g s fresh exits)
    (ok : Bounded g) (inside : s < g.size) (saved : Nat → BitVec w)
    (cache : ∀ i ∈ exits, Exact idx g i (saved i)) :
    Exact idx g s (summary idx fresh exits saved) := by
  intro k
  rw [summary, BitVec.getLsbD_or, merge_bit, merge_bit]
  have h := reuse_any front ok inside (fun i => (seed idx i).getLsbD k.val)
    (fun i => (saved i).getLsbD k.val)
    (fun i hi => by simpa only [seed_bit, decide_eq_true_eq] using cache i hi k)
  simpa only [seed_bit, decide_eq_true_eq, (Region.correct ok inside).exact] using h

def decode (word : BitVec w) : List Nat :=
  ((List.finRange w).filter (fun k => word.getLsbD k.val)).flatMap idx.table

theorem decode_iff {buckets : Nat → List Nat} (faithful : Faithful idx buckets)
    {word : BitVec w} (correct : Exact idx g s word) (id : Nat) :
    id ∈ decode idx word ↔ id ∈ (visit g s).flatMap buckets := by
  unfold Exact at correct
  simp only [decode, List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and, correct]
  constructor
  · rintro ⟨k, ⟨j, hj, slot⟩, hit⟩
    exact ⟨j, hj, by simpa only [faithful j, slot, Option.elim] using hit⟩
  · rintro ⟨j, hj, hit⟩
    rw [faithful j] at hit
    cases slot : idx.slot j with
    | none => simp [slot] at hit
    | some k => exact ⟨k, ⟨j, hj, slot⟩, by simpa [slot] using hit⟩

theorem sources_iff {buckets : Nat → List Nat} (faithful : Faithful idx buckets)
    (front : Frontier g s fresh exits) (ok : Bounded g) (inside : s < g.size)
    (saved : Nat → BitVec w) (cache : ∀ i ∈ exits, Exact idx g i (saved i)) (id : Nat) :
    id ∈ decode idx (summary idx fresh exits saved) ↔ ∃ j, Path g s j ∧ id ∈ buckets j := by
  rw [decode_iff idx faithful (summary_exact idx front ok inside saved cache), List.mem_flatMap]
  simp only [(Region.correct ok inside).exact]

/-- If both projections sort and remove duplicates, recursive scans see
the same IDs in the same order, including when the work budget runs out. -/
theorem ordered_exact {buckets : Nat → List Nat} (faithful : Faithful idx buckets)
    {word : BitVec w} (correct : Exact idx g s word) {xs ys : List Nat}
    (left : xs.Pairwise (· < ·)) (right : ys.Pairwise (· < ·))
    (x : ∀ id, id ∈ xs ↔ id ∈ decode idx word)
    (y : ∀ id, id ∈ ys ↔ id ∈ (visit g s).flatMap buckets) :
    xs = ys := by
  apply List.Perm.eq_of_pairwise (fun _ _ _ _ lt gt => absurd (Nat.lt_trans lt gt)
    (Nat.lt_irrefl _)) left right
  apply (List.perm_ext_iff_of_nodup (left.imp Nat.ne_of_lt) (right.imp Nat.ne_of_lt)).mpr
  exact fun id => (x id).trans ((decode_iff idx faithful correct id).trans (y id).symm)

end Yulang.UnifiedInference.ProductSources
