import Yulang.SelectiveEvidence

/-!
A segment is the still live portion of a saved array or a span of private
frames. Lists are in pop order. A second capture may split the interior of a
segment. The saved value has no pointer to either caller's private cursor.
-/
namespace Yulang.ContinuationSlices

variable {α : Type}

def read : Nat → List (List α) → Option α
  | _, [] => none
  | i, x :: xs => if i < x.length then x[i]? else read (i - x.length) xs

theorem read_eq (i : Nat) (xs : List (List α)) : read i xs = xs.flatten[i]? := by
  induction xs generalizing i with
  | nil => simp [read]
  | cons x xs ih =>
    rw [read, List.flatten_cons]
    split
    · exact (List.getElem?_append_left (by assumption)).symm
    · rw [List.getElem?_append_right (by omega), ih]

def cut : Nat → List (List α) → List (List α) × List (List α)
  | _, [] => ([], [])
  | i, x :: xs =>
    if i < x.length then ([x.take i], x.drop i :: xs)
    else
      let (saved, rest) := cut (i - x.length) xs
      (x :: saved, rest)

theorem cut_eq (i : Nat) (xs : List (List α)) :
    (cut i xs).1.flatten = xs.flatten.take i ∧ (cut i xs).2.flatten = xs.flatten.drop i := by
  induction xs generalizing i with
  | nil => simp [cut]
  | cons x xs ih =>
    rw [cut, List.flatten_cons]
    split
    next h =>
      simp [List.take_append_of_le_length (Nat.le_of_lt h), List.drop_append_of_le_length (Nat.le_of_lt h)]
    next h =>
      have ge := Nat.le_of_not_gt h
      have step := ih (i - x.length)
      simp only [List.flatten_cons, List.take_append, List.drop_append,
        List.take_of_length_le ge, List.drop_of_length_le ge, List.nil_append, step.1, step.2, and_self]

-- The return path can contain fresh private frames as well as an older
-- continuation shared with an independent invocation.
theorem recapture_eq (i : Nat) (privateFrames saved caller next : List (List α)) :
    ((cut i (privateFrames ++ saved ++ caller)).1 ++ next).flatten =
      (privateFrames.flatten ++ saved.flatten ++ caller.flatten).take i ++ next.flatten := by
  rw [List.flatten_append, (cut_eq ..).1, List.flatten_append, List.flatten_append]

-- A long-lived continuation can pin a mostly dead backing array.
-- Count backing slots with multiplicity, excluding any values they own.
structure Span (α : Type) where
  array : List α
  start : Nat
  size : Nat

def contents (s : Span α) := (s.array.drop s.start).take s.size

def compact (s : Span α) : Span α :=
  let live := contents s
  if s.array.length ≤ 2 * live.length then s else ⟨live, 0, live.length⟩

theorem compact_eq (s : Span α) :
    contents (compact s) = contents s ∧ (compact s).array.length ≤ 2 * (contents s).length := by
  unfold compact
  dsimp only
  split
  · exact ⟨rfl, by assumption⟩
  · constructor
    · change List.take (contents s).length ((contents s).drop 0) = contents s
      simp
    · dsimp; omega

theorem compact_all (ss : List (Span α)) :
    ((ss.map compact).map contents).flatten = (ss.map contents).flatten ∧
    ((ss.map compact).map (fun s => s.array.length)).sum ≤ 2 * (ss.map contents).flatten.length := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    have h := compact_eq s
    simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.length_append, h.1, ih.1]
    exact ⟨trivial, by omega⟩

open UnifiedInference.ArrowPackets
open Directed (raw)
open SelectiveEvidence (target shape)
open Windows (attach)

variable {n : Nat} {Key Atom : Type}

def jump (i : Nat) (d : Object n Key Atom) (k : List (Frame n Key Atom))
    (xs : List (List (Frame n Key Atom))) : Option (Head n Key Atom) :=
  let (saved, rest) := cut i xs
  match read i xs with
  | some (.handle _ _ arm env) =>
    let resume := saved.flatten.reverse ++ k
    some (.step (attach rest.flatten.tail.reverse
      (.eval arm (.value d :: .value (.resume resume) :: env))))
  | _ => none

theorem jump_eq (i : Nat) (d : Object n Key Atom) (k : List (Frame n Key Atom))
    (xs : List (List (Frame n Key Atom))) :
    jump i d k xs = SelectiveEvidence.jump i d k xs.flatten := by
  simp only [jump, read_eq, (cut_eq i xs).1, (cut_eq i xs).2, SelectiveEvidence.jump,
    ← List.head?_drop]
  cases xs.flatten.drop i with
  | nil => rfl
  | cons f rest => cases f <;> rfl

-- A static relative address is still valid across any number of seams.
theorem local_eq [DecidableEq Key] (key : Key) (i : Nat) (d : Object n Key Atom)
    (k inner outer : List (Frame n Key Atom)) (xs : List (List (Frame n Key Atom)))
    (view : xs.flatten = inner ++ outer) (cert : target key (inner.map shape) = some i) :
    jump i d k xs = some (Flat.scan (raw key) d k (inner ++ outer)) := by
  rw [jump_eq, view]
  exact SelectiveEvidence.jump_eq key d k inner outer i cert

-- A dynamic search may start in the middle of a segment. Nothing in
-- the statically skipped prefix changes the incoming weights.
theorem outer_eq [DecidableEq Key] (key : Key) (d : Object n Key Atom)
    (k inner outer : List (Frame n Key Atom)) (xs : List (List (Frame n Key Atom)))
    (view : xs.flatten = inner ++ outer)
    (clear : ∀ f ∈ inner, SelectiveEvidence.crosses key (shape f) = true) :
    let parts := cut inner.length xs
    CallingEvidence.run d (CallingEvidence.build key parts.2.flatten) (raw key)
      (parts.1.flatten.reverse ++ k) = Flat.scan (raw key) d k (inner ++ outer) := by
  dsimp only
  rw [(cut_eq ..).1, (cut_eq ..).2, view, List.take_left, List.drop_left]
  exact SelectiveEvidence.outer_eq key d k inner outer clear

end Yulang.ContinuationSlices
