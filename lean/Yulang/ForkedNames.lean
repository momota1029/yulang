import Std

/-!
# Sharing lexical environments across suspended calls

Entries can be concrete ordered name tables. The observer may inspect
the whole table. Edits include insertion, removal and a pointwise change
of a binding. Other state, such as a caller's effect scope, stays with
its frame. Only the name table is shared.
-/
namespace Yulang.UnifiedInference.ForkedNames

variable {E : Type}

abbrev Frames (E : Type) := Nat → E

structure Store (E : Type) where
  address : Nat → Nat
  table : Nat → E

def put {T : Type} (m : Nat → T) (i : Nat) (e : T) : Nat → T :=
  fun j => if j = i then e else m j

def Store.read (s : Store E) (i : Nat) := s.table (s.address i)

def Store.fork (s : Store E) (i j : Nat) : Store E :=
  {s with address := put s.address j (s.address i)}

/-- A fresh address is always available outside a finite set of live
frames. The current one is also suitable when it is privately owned. -/
def Store.Private (s : Store E) (i atSlot : Nat) :=
  ∀ j, j ≠ i → s.address j ≠ atSlot

def Store.edit (s : Store E) (i atSlot : Nat) (f : E → E) : Store E :=
  ⟨put s.address i atSlot, put s.table atSlot (f (s.read i))⟩

theorem fork (s : Store E) (i j : Nat) :
    (s.fork i j).read = put s.read j (s.read i) := by
  funext k
  by_cases eq : k = j <;> simp [put, Store.fork, Store.read, eq]

theorem edit {s : Store E} {i atSlot : Nat} (p : s.Private i atSlot) (f : E → E) :
    (s.edit i atSlot f).read = put s.read i (f (s.read i)) := by
  funext k
  by_cases eq : k = i
  · simp [Store.edit, Store.read, put, eq]
  · simp [Store.edit, Store.read, put, eq, p k eq]

inductive Step (E : Type) where
  | fork (src dst : Nat)
  | edit (dst addr : Nat) (f : E → E)

def ordinary (s : Frames E) : Step E → Frames E
  | .fork i j => put s j (s i)
  | .edit i _ f => put s i (f (s i))

inductive Run : Store E → List (Step E) → Store E → Prop where
  | done (s) : Run s [] s
  | fork {s t : Store E} {i j rest} : Run (s.fork i j) rest t → Run s (.fork i j :: rest) t
  | edit {s t : Store E} {i a f rest} : s.Private i a → Run (s.edit i a f) rest t →
      Run s (.edit i a f :: rest) t

theorem trace {s t : Store E} {ops} (h : Run s ops t) :
    t.read = ops.foldl ordinary s.read := by
  induction h with
  | done _ => rfl
  | fork _ ih => rwa [fork] at ih
  | edit p _ ih => rwa [edit p] at ih

theorem shared {s : Store E} {i j : Nat} (ne : i ≠ j) :
    ¬(s.fork i j).Private j (s.address i) := by
  intro p
  exact p i ne (by simp [Store.fork, put, ne])

/-- Editing one branch never changes what a sibling reads. -/
theorem sibling {s : Store E} {i j a : Nat}
    (ne : i ≠ j) (h : (s.fork i j).Private j a) (f : E → E) :
    ((s.fork i j).edit j a f).read i = s.read i := by
  rw [edit h, fork]
  simp [put, ne]

end Yulang.UnifiedInference.ForkedNames
