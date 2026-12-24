import Std

/-! §8.5. A comparison is an effectful application at the boundary of
a node. The continuation retains the path and both untouched subtrees.
The structural part of rebuilding a path has no comparison operation. -/
namespace Yulang.OrderedTree

variable {K V S : Type}

inductive Tree (K V : Type) where
  | empty
  | node (l : Tree K V) (k : K) (v : V) (r : Tree K V)

open Tree

def entries : Tree K V → List (K × V)
  | empty => []
  | node l k v r => entries l ++ (k, v) :: entries r

def fold (step : S → K × V → S) : Tree K V → S → S
  | empty, s => s
  | node l k v r, s => fold step r (step (fold step l s) (k, v))

theorem traversal (step : S → K × V → S) (t : Tree K V) (s : S) :
    fold step t s = (entries t).foldl step s := by
  induction t generalizing s with
  | empty => rfl
  | node l k v r ihl ihr => simp [fold, entries, ihl, ihr, List.foldl_append]

/-- A left rotation, or a right rotation in the reverse direction.
A double rotation is a composition of two such changes. -/
theorem rotation (a b c : Tree K V) (k j : K) (v w : V) :
    entries (node (node a k v b) j w c) = entries (node a k v (node b j w c)) := by
  simp [entries, List.append_assoc]

/-- A single comparison can be interrupted or resumed with either
answer. Each response produces a fresh next computation. -/
inductive Request (K A : Type) where
  | done (answer : A)
  | ask (a b : K) (resume : Bool → Request K A)

def visit (key here : K) (l same r : Request K S) : Request K S :=
  .ask key here fun smaller =>
    if smaller then l
    else .ask here key fun larger => if larger then r else same

def reply (value : Bool) : Request K S → Request K S
  | .ask _ _ next => next value
  | .done s => .done s

theorem short_circuit (x y : K) (l same r : Request K S) :
    reply true (visit x y l same r) = l := rfl

theorem reverse_only_after_false (x y : K) (l same r : Request K S) :
    reply false (visit x y l same r) =
      .ask y x (fun larger => if larger then r else same) := rfl

theorem equal_replaces_both (l r : Tree K V) (x y : K) (v : V)
    (left right : Request K (Tree K V)) :
    reply false (reply false (visit x y left (.done (node l x v r)) right)) =
      .done (node l x v r) := rfl

inductive Path (K V : Type) where
  | top
  | left (k : K) (v : V) (r : Tree K V) (up : Path K V)
  | right (l : Tree K V) (k : K) (v : V) (up : Path K V)

/-- The path is a value. It can be reused after an independent rebuild.
Only rebalance operations preserving the traversal are admissible. -/
def plug (balance : Tree K V → Tree K V) : Path K V → Tree K V → Tree K V
  | .top, t => t
  | .left k v r up, t => plug balance up (balance (node t k v r))
  | .right l k v up, t => plug balance up (balance (node l k v t))

def before : Path K V → List (K × V)
  | .top => []
  | .left _ _ _ up => before up
  | .right l k v up => before up ++ entries l ++ [(k, v)]

def after : Path K V → List (K × V)
  | .top => []
  | .left k v r up => (k, v) :: entries r ++ after up
  | .right _ _ _ up => after up

theorem rebuild (balance : Tree K V → Tree K V)
    (stable : ∀ t, entries (balance t) = entries t) (p : Path K V) (t : Tree K V) :
    entries (plug balance p t) = before p ++ entries t ++ after p := by
  induction p generalizing t with
  | top => simp [plug, before, after]
  | left k v r up ih => simp [plug, before, after, ih, stable, entries, List.append_assoc]
  | right l k v up ih => simp [plug, before, after, ih, stable, entries, List.append_assoc]

end Yulang.OrderedTree
