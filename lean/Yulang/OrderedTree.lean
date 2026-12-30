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

/-! On the strict scalar path, a successful comparison has no effect and
depends only on its operands. Keep the original two tests in source order.
Heights and sizes denote the correct cached values of map.yu nodes. -/
namespace Update

def height : Tree K V → Nat
  | empty => 0
  | node l _ _ r => 1 + max (height l) (height r)

def count : Tree K V → Nat
  | empty => 0
  | node l _ _ r => 1 + count l + count r

def balanced : Tree K V → Prop
  | empty => True
  | node l _ _ r => balanced l ∧ balanced r ∧
      height l ≤ height r + 1 ∧ height r ≤ height l + 1

variable (lt : K → K → Bool) (key : K) (balance : Tree K V → Tree K V)

def lookup : Tree K V → Option V
  | empty => none
  | node l x v r =>
    if lt key x then lookup l
    else if lt x key then lookup r
    else some v

def put (value : V) : Tree K V → Tree K V
  | empty => node empty key value empty
  | node l x v r =>
    if lt key x then balance (node (put value l) x v r)
    else if lt x key then balance (node l x v (put value r))
    else node l key value r

/-- One descent returns the updated tree and the old binding. Only
inserting a missing key calls balance on the way back up. -/
def change (f : Option V → V) : Tree K V → Tree K V × Option V
  | empty => (node empty key (f none) empty, none)
  | node l x v r =>
    if lt key x then
      let (child, old) := change f l
      let t := node child x v r
      (if old.isSome then t else balance t, old)
    else if lt x key then
      let (child, old) := change f r
      let t := node l x v child
      (if old.isSome then t else balance t, old)
    else (node l key (f (some v)) r, some v)

/-- No laws about rotations or the ordering are needed. A hit preserves
metadata at the changed node and each ancestor. A miss performs exactly
the same sequence of balance operations as an ordinary insertion. -/
theorem change_exact (idle : ∀ t, balanced t → balance t = t)
    (f : Option V → V) (t : Tree K V) (ok : balanced t) :
    let (next, old) := change lt key balance f t
    old = lookup lt key t ∧ next = put lt key balance (f old) t ∧
    (old.isSome → balanced next ∧ height next = height t ∧ count next = count t) := by
  induction t with
  | empty => simp [change, lookup, put]
  | node l x v r ihl ihr =>
    obtain ⟨hl, hr, h⟩ := ok
    simp only [change, lookup, put]
    split
    · obtain ⟨seen, done, keep⟩ := ihl hl
      dsimp only
      refine ⟨seen, ?_⟩
      split
      · rename_i hit
        obtain ⟨good, ht, sz⟩ := keep hit
        have avl : balanced (node (change lt key balance f l).1 x v r) := by
          simp only [balanced, ht]
          exact ⟨good, hr, h⟩
        rw [← done, idle _ avl]
        exact ⟨rfl, fun _ => ⟨avl, by simp [height, ht], by simp [count, sz]⟩⟩
      · rename_i miss
        exact ⟨by rw [done], fun hit => (miss hit).elim⟩
    · split
      · obtain ⟨seen, done, keep⟩ := ihr hr
        dsimp only
        refine ⟨seen, ?_⟩
        split
        · rename_i hit
          obtain ⟨good, ht, sz⟩ := keep hit
          have avl : balanced (node l x v (change lt key balance f r).1) := by
            simp only [balanced, ht]
            exact ⟨hl, good, h⟩
          rw [← done, idle _ avl]
          exact ⟨rfl, fun _ => ⟨avl, by simp [height, ht], by simp [count, sz]⟩⟩
        · rename_i miss
          exact ⟨by rw [done], fun hit => (miss hit).elim⟩
      · exact ⟨rfl, rfl, fun _ => ⟨⟨hl, hr, h⟩, rfl, rfl⟩⟩

/-- The two immutable roots remain independently readable. To find the
new representative after a hit, comparison against itself must be false.
This statement concerns values, not the VM's reference counts. -/
theorem snapshots (f : Option V → V) (t : Tree K V) (old : V)
    (hit : (change lt key balance f t).2 = some old) (strict : lt key key = false) :
    lookup lt key t = some old ∧
    lookup lt key (change lt key balance f t).1 = some (f (some old)) := by
  induction t with
  | empty => simp [change] at hit
  | node l x v r ihl ihr =>
    by_cases left : lt key x
    · simp [change, left] at hit
      simpa [change, lookup, left, hit] using ihl hit
    · by_cases right : lt x key
      · simp [change, left, right] at hit
        simpa [change, lookup, left, right, hit] using ihr hit
      · simp [change, left, right] at hit
        simp [lookup, change, left, right, strict, hit]

end Update
end Yulang.OrderedTree
