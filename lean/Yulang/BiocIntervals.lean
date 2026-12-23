import Std

/-!
Integer intervals use the inclusive start, a nonnegative width and an
exclusive stop. This file states the pure operations used after validating
arguments. It does not model the event sort, the interval index or the VM.
-/

namespace Yulang.Bioc.Intervals

structure Span where
  start : Int
  width : Nat

def stop (x : Span) := x.start + x.width
def contains (x : Span) (p : Int) := x.start ≤ p ∧ p < stop x
def overlaps (x y : Span) := x.start < stop y ∧ y.start < stop x

theorem inclusive (x : Span) (p : Int) :
    contains x p ↔ x.start ≤ p ∧ p ≤ x.start + x.width - 1 := by
  unfold contains stop
  omega

theorem commonPoint (x y : Span) (hx : 0 < x.width) (hy : 0 < y.width) :
    overlaps x y ↔ ∃ p, contains x p ∧ contains y p := by
  unfold overlaps contains stop
  constructor
  · intro h
    by_cases hxy : x.start ≤ y.start
    · exact ⟨y.start, by omega⟩
    · exact ⟨x.start, by omega⟩
  · rintro ⟨p,h⟩
    omega

-- An empty range denotes the boundary between successive positions.
-- It overlaps a span only in its strict interior, and covers no point.
theorem emptyBoundary (p : Int) (y : Span) :
    overlaps ⟨p,0⟩ y ↔ y.start < p ∧ p < stop y := by
  simp [overlaps, stop, and_comm]

theorem emptyCoverage (p q : Int) : ¬ contains ⟨p,0⟩ q := by
  simp [contains, stop]

def events (x : Span) (p : Int) (w : Int) :=
  (if x.start ≤ p then w else 0) - (if stop x ≤ p then w else 0)

theorem eventValue (x : Span) (p w : Int) :
    events x p w = if x.start ≤ p ∧ p < stop x then w else 0 := by
  unfold events stop
  split <;> split <;> split <;> omega

theorem weightedCoverage (xs : List (Span × Int)) (p : Int) :
    (xs.map (fun t => events t.1 p t.2)).sum =
    (xs.map (fun t => if t.1.start ≤ p ∧ p < stop t.1 then t.2 else 0)).sum := by
  simp only [eventValue]

variable {A : Type}

def decode (xs : List (A × Nat)) : List A :=
  xs.flatMap fun t => List.replicate t.2 t.1

theorem decodeLength (xs : List (A × Nat)) :
    (decode xs).length = (xs.map Prod.snd).sum := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [decode] at ih ⊢

theorem coalesce (a : A) (n m : Nat) (xs : List (A × Nat)) :
    decode ((a,n) :: (a,m) :: xs) = decode ((a,n+m) :: xs) := by
  simp [decode, ← List.append_assoc]

-- Nonempty runs in reverse order. A zero width does not break
-- adjacency. The cursor needs only the last value and the run count.
def prependRun [DecidableEq A] (rs : List (A × Nat)) (e : A × Nat) :=
  if e.2 = 0 then rs else
  match rs with
  | [] => [e]
  | r :: tail => if r.1 = e.1 then (r.1, r.2+e.2) :: tail else e :: rs

def cursor (rs : List (A × Nat)) := (rs.head?.map Prod.fst, rs.length)

def advance [DecidableEq A] (c : Option A × Nat) (e : A × Nat) :=
  if e.2 = 0 then c
  else if c.1 = some e.1 then c else (some e.1, c.2+1)

theorem run_capacity [DecidableEq A] (rs xs : List (A × Nat)) :
    xs.foldl advance (cursor rs) = cursor (xs.foldl prependRun rs) := by
  induction xs generalizing rs with
  | nil => rfl
  | cons e xs ih =>
    have eq : advance (cursor rs) e = cursor (prependRun rs e) := by
      cases rs with
      | nil => simp [advance, prependRun, cursor]; split <;> rfl
      | cons r tail =>
        by_cases empty : e.2 = 0
        · simp [advance, prependRun, empty]
        by_cases same : r.1 = e.1 <;> simp [advance, cursor, prependRun, empty, same]
    rw [List.foldl_cons, List.foldl_cons, eq, ih]

theorem run_decode [DecidableEq A] (rs xs : List (A × Nat)) :
    decode (xs.foldl prependRun rs).reverse = decode rs.reverse ++ decode xs := by
  induction xs generalizing rs with
  | nil => simp [decode]
  | cons e xs ih =>
    have eq : decode (prependRun rs e).reverse =
        decode rs.reverse ++ List.replicate e.2 e.1 := by
      by_cases empty : e.2 = 0
      · simp [prependRun, empty]
      cases rs with
      | nil => simp [decode, prependRun, empty]
      | cons r tail =>
        by_cases same : r.1 = e.1 <;>
          simp [decode, prependRun, empty, same, List.append_assoc]
    rw [List.foldl_cons, ih, eq, List.append_assoc]
    simp [decode]

theorem run_end (before : List (A × Nat)) (r : A × Nat) :
    (decode (before ++ [r])).length = (decode before).length + r.2 := by
  simp [decodeLength]

-- Align two runs for exactly as many positions as both have left.
-- The longer run's residual prefix stays in front of its own tail.
theorem common_fragment {B : Type} (a : A) (b : B) (n m : Nat)
    (xs : List A) (ys : List B) :
    let k := min n m
    (List.replicate n a ++ xs).zip (List.replicate m b ++ ys) =
      List.replicate k (a,b) ++ (List.replicate (n-k) a ++ xs).zip
        (List.replicate (m-k) b ++ ys) := by
  dsimp only
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    cases m with
    | zero => simp
    | succ m =>
      rw [show min (n+1) (m+1) = min n m + 1 by omega]
      simp [List.replicate_succ, ih]

def selectedRuns (blocks : List ((A × Bool) × Nat)) : List (A × Nat) :=
  blocks.filterMap fun ((a,keep),n) => if keep then some (a,n) else none

theorem decode_selection (blocks : List ((A × Bool) × Nat)) :
    decode (selectedRuns blocks) = ((decode blocks).filter Prod.snd).map Prod.fst := by
  induction blocks with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨⟨a,b⟩,n⟩
    cases b <;> simp [decode, selectedRuns] at ih ⊢ <;> simp [ih]

end Yulang.Bioc.Intervals
