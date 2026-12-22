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

end Yulang.Bioc.Intervals
