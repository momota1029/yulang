import Std

/-!
Only the selected list is visible. Join the length and each payload word
separately, filling absent slots with zero. An input may already have padding
from earlier joins. Lengths are mathematical naturals. This models pure
values after evaluation, leaving guards, effects and machine code out of scope.
-/
namespace Yulang.BranchRows

structure Row where
  len : Nat
  words : List Int64

def Row.read (r : Row) := r.words.take r.len

def pad (width : Nat) (xs : List Int64) :=
  xs ++ List.replicate (width - xs.length) 0

def phi (test : Bool) (a b : α) : α := if test then a else b

def join (test : Bool) (a b : Row) : Row :=
  let width := max a.words.length b.words.length
  ⟨phi test a.len b.len, List.zipWith (phi test) (pad width a.words) (pad width b.words)⟩

private theorem zipPhi (test : Bool) (xs ys : List Int64) (h : xs.length = ys.length) :
    List.zipWith (phi test) xs ys = phi test xs ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => cases test <;> rfl
    | cons y ys => nomatch h
  | cons x xs ih =>
    cases ys with
    | nil => nomatch h
    | cons y ys =>
      have same := ih ys (Nat.succ.inj h)
      cases test <;> exact congrArg (List.cons _) same

private theorem pad_length {n : Nat} (xs : List Int64) (h : xs.length ≤ n) :
    (pad n xs).length = n := by
  simp [pad, Nat.add_sub_of_le h]

theorem join_spec (test : Bool) (a b : Row)
    (ha : a.len ≤ a.words.length) (hb : b.len ≤ b.words.length) :
    (join test a b).words.length = max a.words.length b.words.length ∧
    (join test a b).len ≤ (join test a b).words.length ∧
    (join test a b).read = phi test a.read b.read := by
  have left := pad_length a.words (Nat.le_max_left _ b.words.length)
  have right := pad_length b.words (Nat.le_max_right a.words.length _)
  simp only [Row.read, join, zipPhi test _ _ (left.trans right.symm)]
  cases test <;> simp only [phi, ite_true, Bool.false_eq_true, ite_false, left, right, true_and]
  · exact ⟨Nat.le_trans hb (Nat.le_max_right _ _), List.take_append_of_le_length hb⟩
  · exact ⟨Nat.le_trans ha (Nat.le_max_left _ _), List.take_append_of_le_length ha⟩

inductive Tree where
  | leaf (xs : List Int64)
  | branch (test : Bool) (a b : Tree)

def Tree.width : Tree → Nat
  | .leaf xs => xs.length
  | .branch _ a b => max a.width b.width

def Tree.selected : Tree → List Int64
  | .leaf xs => xs
  | .branch test a b => if test then a.selected else b.selected

def Tree.pack : Tree → Row
  | .leaf xs => ⟨xs.length, xs⟩
  | .branch test a b => join test a.pack b.pack

theorem nested (t : Tree) :
    t.pack.words.length = t.width ∧ t.pack.len ≤ t.pack.words.length ∧
    t.pack.read = t.selected := by
  induction t with
  | leaf xs => simp [Tree.pack, Tree.width, Row.read, Tree.selected]
  | branch test a b left right =>
    obtain ⟨width, fits, read⟩ := join_spec test a.pack b.pack left.2.1 right.2.1
    rw [left.1, right.1] at width
    rw [left.2.2, right.2.2] at read
    exact ⟨width, fits, read⟩

#print axioms join_spec
#print axioms nested

end Yulang.BranchRows
