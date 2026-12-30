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

/-! A field transferred between versions of the same tree can hold a
packet whose whole job is to forward the previous packet. Strip only
the leading tags certified as transparent. A wrapper changing a grant
is an ordinary code site, even when the payload is another packet. -/

def peel (pass : List Nat) : Packet E → Packet E
  | .leaf s v => .leaf s v
  | .wrap s v p => if s ∈ pass then peel pass p else .wrap s v p

inductive Prefix (pass : List Nat) : Packet E → Packet E → Prop where
  | stop (p) : Prefix pass p p
  | step {s v p q} : s ∈ pass → Prefix pass p q → Prefix pass (.wrap s v p) q

def Ready (pass : List Nat) : Packet E → Prop
  | .leaf .. => True
  | .wrap s .. => s ∉ pass

theorem peel_iff {pass : List Nat} {p q : Packet E} :
    peel pass p = q ↔ Prefix pass p q ∧ Ready pass q := by
  constructor
  · rintro rfl
    induction p with
    | leaf => exact ⟨.stop _, trivial⟩
    | wrap s v p ih =>
      by_cases h : s ∈ pass
      · rw [peel, ite_eq_left h]
        exact ⟨.step h ih.1, ih.2⟩
      · rw [peel, ite_eq_right h]
        exact ⟨.stop _, h⟩
  · rintro ⟨path, halt⟩
    induction path with
    | stop p =>
      cases p with
      | leaf => rfl
      | wrap => exact ite_eq_right halt
    | step inside _ ih => rw [peel, ite_eq_left inside, ih halt]

/-- Missing code remains observable. Transparent tags need no arm in
the smaller table. Inner calls in the residual packet must use their
own code sites, distinct from the forwarding prefix. -/
theorem forwarded (code : Code E F) (pass table : List Nat)
    (transparent : ∀ s ∈ pass, ∀ v f, code s v (some f) = f)
    (p : Packet E) (separate : ∀ s ∈ sites (peel pass p), s ∉ pass) :
    dispatch code (pass ++ table) p = dispatch code table (peel pass p) := by
  generalize h : peel pass p = q at separate ⊢
  have path := (peel_iff.mp h).1
  clear h
  induction path with
  | stop p =>
    rw [executes, executes]
    have eq : (sites p).all (· ∈ pass ++ table) = (sites p).all (· ∈ table) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true, decide_eq_true_eq, List.mem_append]
      exact ⟨fun ok s mem => (ok s mem).resolve_left (separate s mem),
        fun ok s mem => .inr (ok s mem)⟩
    rw [eq]
  | @step s v p q inside _ ih =>
    rw [dispatch, ite_eq_left (List.mem_append.mpr (.inl inside)), ih separate]
    cases dispatch code table q <;> simp [transparent s inside]

theorem fold_forwarded {A : Type} (code : Code E F) (pass table : List Nat)
    (transparent : ∀ s ∈ pass, ∀ v f, code s v (some f) = f)
    (step : A → Nat → Option F → A) (xs : List (Nat × Packet E)) (a : A)
    (separate : ∀ e ∈ xs, ∀ s ∈ sites (peel pass e.2), s ∉ pass) :
    xs.foldl (fun z e => step z e.1 (dispatch code (pass ++ table) e.2)) a =
      xs.foldl (fun z e => step z e.1 (dispatch code table (peel pass e.2))) a := by
  induction xs generalizing a with
  | nil => rfl
  | cons e xs ih =>
    simp only [List.foldl_cons]
    rw [forwarded code pass table transparent e.2 (separate e (by simp))]
    exact ih _ fun f mem => separate f (by simp [mem])

/-!
A recursive fold may return its accumulator extended by new rows.
Keep the frozen prefix and its end offset together. A step can add
zero or more rows and can retain the entire key/packet pair, just the
packet, or a product containing it. The step, layout and packet code
table are inputs. Deciding whether a source-level function has this
shape and implementing parallel register copies are outside the model.
-/
namespace Collected

variable {A : Type}

structure Buffer (A : Type) where
  items : List A
  size : Nat

def extend (b : Buffer A) (xs : List A) : Buffer A :=
  ⟨b.items ++ xs, b.size + xs.length⟩

def visit (emit : Nat × Packet E → List A) : Tree E → Buffer A → Buffer A
  | .tip, b => b
  | .node k v l r, b => visit emit r (extend (visit emit l b) (emit (k, v)))

theorem visit_eq (emit : Nat × Packet E → List A) (t : Tree E) (b : Buffer A) :
    visit emit t b = extend b ((entries t).flatMap emit) := by
  induction t generalizing b with
  | tip => simp [visit, entries, extend]
  | node k v l r hl hr =>
    rw [visit, hr, hl]
    simp [entries, extend, List.append_assoc, Nat.add_assoc]

theorem size_iff (emit : Nat × Packet E → List A) (t : Tree E) (b : Buffer A) :
    (visit emit t b).size = (visit emit t b).items.length ↔ b.size = b.items.length := by
  rw [visit_eq]
  simp [extend]

def read (b : Buffer A) (i : Nat) : Option A :=
  if i < b.size then b.items[i]? else none

private theorem read_valid (b : Buffer A) (valid : b.size = b.items.length) (i : Nat) :
    read b i = b.items[i]? := by
  unfold read
  by_cases h : i < b.size
  · rw [ite_eq_left h]
  · rw [ite_eq_right h, List.getElem?_eq_none (by omega)]

theorem read_eq (emit : Nat × Packet E → List A) (t : Tree E) (b : Buffer A)
    (valid : b.size = b.items.length) (i : Nat) :
    read (visit emit t b) i = (b.items ++ (entries t).flatMap emit)[i]? := by
  have ok := (size_iff emit t b).mpr valid
  rw [read_valid _ ok, visit_eq]
  rfl

theorem old_prefix (emit : Nat × Packet E → List A) (t : Tree E) (b : Buffer A)
    (valid : b.size = b.items.length) (i : Nat) (before : i < b.size) :
    read (visit emit t b) i = read b i := by
  rw [read_eq emit t b valid, read, ite_eq_left before, List.getElem?_append_left]
  exact valid ▸ before

def toList (t : Tree E) : Buffer (Nat × Packet E) :=
  visit (fun p => [p]) t ⟨[], 0⟩

theorem at_index (t : Tree E) (i : Nat) : read (toList t) i = (entries t)[i]? := by
  unfold toList
  rw [read_eq _ _ _ rfl]
  simp

/-- The selected key and all of its captures belong to the same row.
    No dispatch is attempted when the index is outside the tree. -/
theorem dispatch_iff (code : Code E F) (table : List Nat) (t : Tree E) (i : Nat) (k : Nat) (f : F) :
    ((read (toList t) i).bind fun p => (dispatch code table p.2).map (p.1, ·)) = some (k, f) ↔
      ∃ p, (entries t)[i]? = some (k, p) ∧ sites p ⊆ table ∧ value code p = f := by
  rw [at_index]
  cases h : (entries t)[i]? with
  | none => simp
  | some kv =>
    rcases kv with ⟨j,p⟩
    simp only [Option.bind_some, executes, List.all_eq_true, decide_eq_true_eq]
    split
    · simp_all [List.subset_def, and_assoc]
    · rename_i miss
      have notCovered : ¬sites p ⊆ table := fun covered => miss fun _ mem => covered mem
      simp [notCovered]

end Collected

end Yulang.TreeCallbacks
