import Std

/-!
# Fusing operator evidence with the traversal of its suppliers

A comparison needs the whole join at its operands. An external dependency
may transfer a *function* of that join. For example, whether division has a
numeric lower bound depends on all the alternatives and on openness.
An edge within the same component is never such a transfer.

Two schedules may visit different sets of components and emit local
contributions or exits in different orders. A schedule supplies evidence
only on its visited part. Neither discovery numbers nor SCC names occur in
the statement of agreement.
-/
namespace Yulang.UnifiedInference.OperatorFold

variable {V L A P : Type}

structure Algebra (A P : Type) where
  empty : A
  join : A → A → A
  observes : A → P → Prop
  ext : ∀ {a b}, (∀ p, observes a p ↔ observes b p) → a = b
  zero : ∀ p, ¬observes empty p
  union : ∀ a b p, observes (join a b) p ↔ observes a p ∨ observes b p

structure Input (V L A : Type) where
  edge : V → L → V → Prop
  here : V → A
  send : V → L → V → A → A

inductive Event (V L : Type) where
  | atPort (v : V)
  | exit (v : V) (l : L) (w : V)

variable (g : Input V L A) (a : Algebra A P)

/-- Edges point to suppliers, including a temporary edge from the
associated output to the carrier of a division. -/
inductive Path : V → V → Prop
  | refl (x) : Path x x
  | step {x y z l} : Path x y → g.edge y l z → Path x z

def Same (x y : V) := Path g x y ∧ Path g y x

def contributes (root : V) : Event V L → Prop
  | .atPort v => Same g root v
  | .exit v l w => Same g root v ∧ g.edge v l w ∧ ¬Same g root w

/-- Build the event stream of a component in any enumeration of its
members, using only each member's own adjacency. The second endpoint of
an internal edge contributes via its local event, never via send. -/
def stream (ports : List V) (rows : V → List (L × V)) (outside : V → Bool) :=
  ports.flatMap fun v =>
    Event.atPort v :: (rows v).filterMap fun (l,w) =>
      if outside w then some (.exit v l w) else none

theorem stream_exact (x : V) (ports : List V) (rows : V → List (L × V))
    (outside : V → Bool) (members : ∀ y, y ∈ ports ↔ Same g x y)
    (adj : ∀ v l w, (l,w) ∈ rows v ↔ g.edge v l w)
    (exits : ∀ y, outside y = true ↔ ¬Same g x y) (e : Event V L) :
    e ∈ stream ports rows outside ↔ contributes g x e := by
  cases e with
  | atPort v =>
    simp [stream, List.mem_filterMap, contributes, members]
  | exit v l w =>
    simp [stream, List.mem_filterMap, Prod.exists, contributes]
    constructor
    · rintro ⟨u, hu, k, z, hz, h, rfl, rfl, rfl⟩
      exact ⟨(members _).mp hu, (adj _ _ _).mp hz, (exits _).mp h⟩
    · rintro ⟨hv, hw, h⟩
      exact ⟨v, (members v).mpr hv, l, w, (adj _ _ _).mpr hw, by simp [(exits w).mpr h]⟩

def emit (answer : V → A) : Event V L → A
  | .atPort v => g.here v
  | .exit v l w => g.send v l w (answer w)

def collect (answer : V → A) (xs : List (Event V L)) : A :=
  xs.foldr (fun e rest => a.join (emit g answer e) rest) a.empty

theorem member (answer : V → A) (xs : List (Event V L)) (p : P) :
    a.observes (collect g a answer xs) p ↔
      ∃ e ∈ xs, a.observes (emit g answer e) p := by
  induction xs with
  | nil => simp [collect, a.zero]
  | cons e xs ih =>
    change a.observes (a.join (emit g answer e) (collect g a answer xs)) p ↔ _
    simp [a.union, ih, List.mem_cons, or_and_right, exists_or]

/-- When a child is still on the active stack, its unfinished contributions
go to the current component unchanged. A closed child contributes one
exit instead, on the completed answer. -/
theorem append (answer : V → A) (xs ys : List (Event V L)) :
    collect g a answer (xs ++ ys) =
      a.join (collect g a answer xs) (collect g a answer ys) := by
  apply a.ext
  intro p
  simp [a.union, member, or_and_right, exists_or]

/-- A certificate for a complete traversal of a predecessor-closed region.
Only members and exits, not their multiplicity or order, are prescribed. -/
structure Run where
  seen : V → Prop
  order : V → Nat
  events : V → List (Event V L)
  answer : V → A
  covers : ∀ x, seen x → ∀ e, e ∈ events x ↔ contributes g x e
  earlier : ∀ x, seen x → ∀ v l w, contributes g x (.exit v l w) →
    seen w ∧ order w < order x
  computes : ∀ x, seen x → answer x = collect g a answer (events x)

variable {g a}

/-- The transfer on an edge need not commute with join, be monotone,
or preserve the bottom element. Only whole answers cross an exit. -/
theorem agree (left right : Run g a) (x : V)
    (hx : left.seen x) (hy : right.seen x) :
    left.answer x = right.answer x := by
  suffices ∀ n y, left.order y = n → left.seen y → right.seen y →
      left.answer y = right.answer y from this _ x rfl hx hy
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro y hn hl hr
    have same : ∀ e, contributes g y e → emit g left.answer e = emit g right.answer e := by
      intro e h
      cases e with
      | atPort => rfl
      | exit v l w =>
        obtain ⟨hw, lt⟩ := left.earlier y hl v l w h
        have he := (right.earlier y hr v l w h).1
        have eq := ih _ (hn ▸ lt : left.order w < n) w rfl hw he
        simp only [emit, eq]
    rw [left.computes y hl, right.computes y hr]
    apply a.ext
    intro p
    simp only [member, left.covers y hl, right.covers y hr]
    constructor
    · rintro ⟨e, h, obs⟩
      exact ⟨e, h, same e h ▸ obs⟩
    · rintro ⟨e, h, obs⟩
      exact ⟨e, h, (same e h).symm ▸ obs⟩

end Yulang.UnifiedInference.OperatorFold

/-! Reuse the address index across separate traversals, including
speculative branches that reuse the same port numbers. Only positions
pointing back to the requested port are hits. -/
namespace Yulang.UnifiedInference.OperatorFold.Scratch

variable {A : Type}

structure Table (A : Type) where
  index : Nat → Nat
  rows : List (Nat × A)

def lookup (t : Table A) (i : Nat) : Option A :=
  match t.rows[t.index i]? with
  | some (j, a) => if j = i then some a else none
  | none => none

def push (t : Table A) (i : Nat) (a : A) : Table A :=
  ⟨fun j => if i = j then t.rows.length else t.index j, t.rows ++ [(i, a)]⟩

theorem reset (index : Nat → Nat) (i : Nat) :
    lookup (A := A) ⟨index, []⟩ i = none := by
  simp [lookup]

theorem update (t : Table A) (i : Nat) (a : A) (j : Nat) :
    lookup (push t i a) j = if i = j then some a else lookup t j := by
  by_cases e : i = j
  · subst j
    simp [push, lookup]
  simp only [push, lookup, ite_eq_right e]
  by_cases h : t.index j < t.rows.length
  · rw [List.getElem?_append_left h]
  rw [List.getElem?_append_right (by omega), List.getElem?_eq_none (by omega : t.rows.length ≤ t.index j)]
  cases t.index j - t.rows.length <;> simp [e]

end Yulang.UnifiedInference.OperatorFold.Scratch
