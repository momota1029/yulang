import Std

/- A key table may contain multiple references to the same ID. Freezing
   a payload does not coalesce IDs. No relation between keys and indices
   needs to be assumed. -/
namespace Slots

variable {Id Atom Val Key : Type} [DecidableEq Id]
variable (seed : Atom → Val)

abbrev Store (Id Atom Val : Type) := Id → Sum Atom Val

def read (s : Store Id Atom Val) (i : Id) : Val :=
  (s i).elim seed id

def edit (s : Store Id Atom Val) (i : Id) (f : Val → Val) : Store Id Atom Val :=
  fun j => if j = i then .inr (f (read seed s i)) else s j

theorem lookup (s : Store Id Atom Val) (i : Id) (f : Val → Val)
    (table : Key → Id) (key : Key) :
    read seed (edit seed s i f) (table key) =
      if table key = i then f (read seed s i) else read seed s (table key) := by
  by_cases e : table key = i <;> simp [read, edit, e]

def eager (s : Id → Val) (i : Id) (f : Val → Val) : Id → Val :=
  fun j => if j = i then f (s i) else s j

theorem step (s : Store Id Atom Val) (i : Id) (f : Val → Val) :
    read seed (edit seed s i f) = eager (read seed s) i f := by
  funext j
  exact lookup seed s i f id j

theorem replay (s : Store Id Atom Val) (ops : List (Id × (Val → Val))) :
    read seed (ops.foldl (fun t op => edit seed t op.1 op.2) s) =
      ops.foldl (fun t op => eager t op.1 op.2) (read seed s) := by
  induction ops generalizing s with
  | nil => rfl
  | cons head rest ih =>
    simp only [List.foldl_cons, ih, step]

#print axioms lookup
#print axioms replay
end Slots
