import Std

/-! The cached height and size depend only on the shape of a tree.
    Record an in-order traversal to retain changes to both the key
    representative and its value, including below an unchanged spine. -/
namespace AvlRebuild

inductive Tree (α : Type)
  | leaf
  | node (l : Tree α) (x : α) (r : Tree α)

variable {α : Type}
open Tree

def height : Tree α → Nat
  | leaf => 0
  | node l _ r => 1 + max (height l) (height r)

def count : Tree α → Nat
  | leaf => 0
  | node l _ r => 1 + count l + count r

def items : Tree α → List α
  | leaf => []
  | node l x r => items l ++ x :: items r

def cache (l r : Tree α) := (1 + max (height l) (height r), 1 + count l + count r)

inductive Spine (α : Type)
  | hole
  | left (rest : Spine α) (x : α) (r : Tree α)
  | right (l : Tree α) (x : α) (rest : Spine α)

def fill (t : Tree α) : Spine α → Tree α
  | .hole => t
  | .left s x r => node (fill t s) x r
  | .right l x s => node l x (fill t s)

theorem replace (s : Spine α) (l r : Tree α) (x y : α) :
    height (fill (node l x r) s) = height (fill (node l y r) s) ∧
    count (fill (node l x r) s) = count (fill (node l y r) s) := by
  induction s with
  | hole => simp [fill, height, count]
  | left s a b ih => simp [fill, height, count, ih.1, ih.2]
  | right a b s ih => simp [fill, height, count, ih.1, ih.2]

theorem cached (l r : Tree α) (x : α) :
    cache l r = (height (node l x r), count (node l x r)) := rfl

theorem inorder (s : Spine α) :
    ∃ pre post : List α, ∀ t, items (fill t s) = pre ++ items t ++ post := by
  induction s with
  | hole => exact ⟨[], [], by simp [fill]⟩
  | left s a b ih =>
    obtain ⟨pre, post, h⟩ := ih
    exact ⟨pre, post ++ a :: items b, by simp [fill, items, h]⟩
  | right a b s ih =>
    obtain ⟨pre, post, h⟩ := ih
    exact ⟨items a ++ b :: pre, post, by simp [fill, items, h]⟩

#print axioms replace
#print axioms cached
#print axioms inorder
end AvlRebuild
