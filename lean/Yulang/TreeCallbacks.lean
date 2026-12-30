import Yulang.ClosureCopies

/-!
# One callable parameter of a recursive tree (§4.3, §3c.6)

Nodes at different depths hold independent packets. The parameter
shares a table of code sites, even across old and new versions of the
tree. Observe the packets in traversal order, ignoring cached sizes.
The two rotation laws work in either direction.

The parameter position, the graph of packet sources, the code for a
site and the decoding of each packet are given. We do not verify the
ordering of keys, the balance criterion or the VM's capture layout.
-/
namespace Yulang.TreeCallbacks
open ClosureFolds ClosureCopies

inductive Tree (E : Type) where
  | tip
  | node (key : Nat) (payload : Packet E) (left right : Tree E)

variable {E F : Type} {g : Graph} {root : Nat}

def entries : Tree E → List (Nat × Packet E)
  | .tip => []
  | .node k v l r => entries l ++ (k, v) :: entries r

theorem single (a b c : Tree E) (i j : Nat) (x y : Packet E) :
    entries (.node j y (.node i x a b) c) = entries (.node i x a (.node j y b c)) := by
  simp [entries, List.append_assoc]

theorem double (a b c d : Tree E) (i j k : Nat) (x y z : Packet E) :
    entries (.node k z (.node i x a (.node j y b c)) d) =
      entries (.node j y (.node i x a b) (.node k z c d)) ∧
    entries (.node i x a (.node k z (.node j y b c) d)) =
      entries (.node j y (.node i x a b) (.node k z c d)) := by
  simp [entries, List.append_assoc]

def Safe (g : Graph) (root : Nat) (t : Tree E) : Prop :=
  ∀ e ∈ entries t, Stored g root e.2

theorem node_iff {k : Nat} {p : Packet E} {l r : Tree E} :
    Safe g root (.node k p l r) ↔ Safe g root l ∧ Stored g root p ∧ Safe g root r := by
  simp only [Safe, entries, List.forall_mem_append, List.forall_mem_cons]

/-- Choose the search path according to the actual sequence of comparisons.
Equal keys use the replacement, without rewriting the old node. -/
def put (cmp : Nat → Ordering) (k : Nat) (v : Packet E) : Tree E → Tree E
  | .tip => .node k v .tip .tip
  | .node i p l r =>
    match cmp i with
    | .lt => .node i p (put cmp k v l) r
    | .eq => .node k v l r
    | .gt => .node i p l (put cmp k v r)

theorem install {p : Packet E} {t : Tree E} (cmp : Nat → Ordering) (k : Nat)
    (old : Safe g root t) (next : Stored g root p) : Safe g root (put cmp k p t) := by
  induction t with
  | tip => simpa [put, Safe, entries] using next
  | node i v l r ihl ihr =>
    obtain ⟨a, b, c⟩ := node_iff.mp old
    cases h : cmp i <;> simp [put, h, node_iff, a, b, c, ihl a, ihr c, next]

theorem retain {s t : Tree E} (prior : Safe g root s)
    (keep : (entries t).Sublist (entries s)) : Safe g root t :=
  fun e member => prior e (keep.subset member)

def lookup (cmp : Nat → Ordering) : Tree E → Option (Packet E)
  | .tip => none
  | .node i v l r =>
    match cmp i with
    | .lt => lookup cmp l
    | .eq => some v
    | .gt => lookup cmp r

theorem read {t : Tree E} {p : Packet E} {cmp : Nat → Ordering}
    (ok : Safe g root t) (found : lookup cmp t = some p) : Stored g root p := by
  induction t with
  | tip => simp [lookup] at found
  | node i v l r ihl ihr =>
    obtain ⟨a, b, c⟩ := node_iff.mp ok
    cases h : cmp i <;> simp [lookup, h] at found
    · exact ihl a found
    · exact found ▸ b
    · exact ihr c found

theorem serves (code : Code E F) (table : List Nat)
    (covers : ∀ t, Possible g root t → t ∈ table) {s : Tree E} {p : Packet E}
    {cmp : Nat → Ordering} (ok : Safe g root s) (found : lookup cmp s = some p) :
    dispatch code table p = some (value code p) := by
  rw [dispatch_iff]
  exact fun {t} inside => covers _ ((read ok found).possible t inside)

theorem lookup_iff (code : Code Unit F) (table : List Nat) :
    (∀ s cmp p, Safe g root s → lookup cmp s = some p →
      dispatch code table p = some (value code p)) ↔
      ∀ t, Possible g root t → t ∈ table := by
  refine ⟨fun all => (ClosureCopies.least table code).mp ?_, fun h _ _ _ => serves code table h⟩
  intro p saved
  apply all (.node 0 p .tip .tip) (fun _ => .eq)
  · simpa [Safe, entries] using saved
  · rfl

end Yulang.TreeCallbacks
