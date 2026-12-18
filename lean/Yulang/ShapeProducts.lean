/-! Field ports in the value skeleton. The traversal of a finite map
visits each key once, in order. Keys and ports are represented by naturals.
A shared table denotes the same map as its private copy. Allocation and the
implementation of the ordered map are outside this model. -/
namespace Yulang.ShapeProducts

abbrev Table := Nat → Option Nat
abbrev Entry := Nat × Nat

def put (table : Table) (field : Entry) : Table :=
  fun key => if key = field.1 then some field.2 else table key

/-- Keep the port on the left and enqueue an equation for each common key. -/
def merge (left : Table) : List Entry → Table × List (Nat × Nat)
  | [] => (left, [])
  | field :: rest =>
    match left field.1 with
    | none => merge (put left field) rest
    | some v =>
      let (result, children) := merge left rest
      (result, (v, field.2) :: children)

/-- A complete traversal of a right map with unique keys can be installed
directly into an empty slot. There are no child equations in this case. -/
theorem disjoint (left : Table) (right : List Entry)
    (unique : (right.map Prod.fst).Nodup)
    (fresh : ∀ key ∈ right.map Prod.fst, left key = none) :
    merge left right = (right.foldl put left, []) := by
  induction right generalizing left with
  | nil => rfl
  | cons field rest ih =>
    rw [List.map_cons] at unique fresh
    cases unique with
    | cons disjoint tail =>
      rw [merge, fresh _ (List.mem_cons_self ..)]
      apply ih _ tail
      intro key h
      have ne : key ≠ field.1 := fun eq => disjoint key h eq.symm
      rw [put, ite_eq_right ne]
      exact fresh _ (List.mem_cons_of_mem _ h)

/-- Reading a subset of the left table preserves the entire table.
The ordered equations still include every occurrence of a port. -/
theorem covered (left : Table) (right : List Entry)
    (present : ∀ field ∈ right, ∃ v, left field.1 = some v) :
    merge left right =
      (left, right.filterMap fun field => (left field.1).map (·, field.2)) := by
  induction right with
  | nil => rfl
  | cons field rest ih =>
    obtain ⟨v, found⟩ := present field (List.mem_cons_self ..)
    rw [merge, found, List.filterMap_cons]
    rw [ih (fun x h => present x (List.mem_cons_of_mem _ h))]
    dsimp only
    rw [found]
    rfl

end Yulang.ShapeProducts
