import Std

/-!
One constructor with no payload or a positional tuple. Fields are already
interpreted values. The observable data include the cached mobility bit.
The two inline capacities share a proof since only occupied fields are read.

A private edit starts after isolation of the writable path. Correct checking
of the tag, field mobility, Rust ownership and weak references, and the
instruction selection in the VM lie outside this model.
-/
namespace Yulang.NodeStorage

variable {Tag α : Type} {mobile : α → Bool}

inductive Storage (Tag : Type) (mobile : α → Bool) where
  | boxed (tag : Tag) (payload : Option (List α))
  | node (tag : Tag) (fields : List α) (width : 2 ≤ fields.length ∧ fields.length ≤ 6)
      (plain : fields.any mobile = false)

def view : Storage Tag mobile → Tag × Option (List α) × Bool
  | .boxed tag payload => (tag, payload, payload.any (·.any mobile))
  | .node tag xs _ _ => (tag, some xs, false)

/-- The caller decides which tags admit fresh positional arguments. -/
def store (eligible : Tag → Bool) (mobile : α → Bool) (tag : Tag) (xs : List α) :
    Storage Tag mobile :=
  if h : eligible tag = true ∧ (2 ≤ xs.length ∧ xs.length ≤ 6) ∧ xs.any mobile = false then
    .node tag xs h.2.1 h.2.2
  else
    .boxed tag (some xs)

theorem construct (eligible : Tag → Bool) (mobile : α → Bool) (tag : Tag) (xs : List α) :
    view (store eligible mobile tag xs) = view (mobile := mobile) (.boxed tag (some xs)) := by
  unfold store
  split
  · next h => simp [view, h.2.2]
  · rfl

theorem plain_set {xs : List α} {x : α} (i : Nat) (old : xs.any mobile = false)
    (new : mobile x = false) : (xs.set i x).any mobile = false := by
  apply List.any_eq_false.mpr
  intro y member
  rcases List.mem_or_eq_of_mem_set member with h | rfl
  · exact List.any_eq_false.mp old y h
  · simp [new]

/-- One parent frame replaces a child and may also change the parent tag.
The caller has checked both the original node and the selected index. -/
def edit (tag : Tag) (i : Nat) (x : α) (plain : mobile x = false) :
    Storage Tag mobile → Storage Tag mobile
  | .boxed _ payload => .boxed tag (payload.map (·.set i x))
  | .node _ xs width old => .node tag (xs.set i x) (by simpa using width)
      (plain_set i old plain)

theorem update {s : Storage Tag mobile} {old : Tag} {xs : List α}
    (input : view s = (old, some xs, false)) (tag : Tag) (i : Nat)
    (x : α) (plain : mobile x = false) :
    view (edit tag i x plain s) = (tag, some (xs.set i x), false) := by
  cases s with
  | boxed a payload =>
    simp [view] at input
    rcases input with ⟨_, rfl, h⟩
    simp [view, edit, plain_set i h plain]
  | node a fields width h =>
    simp [view] at input
    rw [← input.2]
    rfl

/-- Reading any position after a valid write sees only the chosen change.
The observation also covers an out-of-range read. -/
theorem read_after_update {s : Storage Tag mobile} {old : Tag} {xs : List α}
    (input : view s = (old, some xs, false)) (tag : Tag) {i : Nat} (valid : i < xs.length)
    (x : α) (plain : mobile x = false) (j : Nat) :
    (view (edit tag i x plain s)).2.1.bind (·[j]?) =
      if i = j then some x else xs[j]? := by
  rw [update input]
  simp [List.getElem?_set, valid]

#print axioms construct
#print axioms plain_set
#print axioms update
#print axioms read_after_update

end Yulang.NodeStorage
