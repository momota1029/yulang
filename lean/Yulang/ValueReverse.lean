import Yulang.ValueSeeds

/-!
# A reverse index for the least value assignment

Group the incoming edges of each variable once. A query traverses the
predecessors of its target, then selects the original seeds in order.
The worklist and its finite capacity follow `FiniteWorklist.explore`,
with membership in a tree set in place of the visited list.
-/

namespace Yulang.ValueBounds.Reverse

open StructuralBase
variable {n : Nat} {RowType : Type u}

abbrev Index (n : Nat) := Std.TreeMap (Fin n) (List (Fin n))

def predecessors (idx : Index n) (target : Fin n) : List (Fin n) :=
  idx.getD target []

private def add (idx : Index n) : Constraint n RowType → Index n
  | .flow x y => idx.insert y (x :: predecessors idx y)
  | _ => idx

def index (p : Problem n RowType) : Index n := p.foldl add ∅

private theorem mem_fold (p : Problem n RowType) (idx : Index n) (x y : Fin n) :
    x ∈ predecessors (p.foldl add idx) y ↔ .flow x y ∈ p ∨ x ∈ predecessors idx y := by
  induction p generalizing idx with
  | nil => simp
  | cons c p ih =>
    rw [List.foldl_cons, ih, List.mem_cons]
    cases c with
    | flow a b =>
      by_cases h : b = y
      · subst b
        simp only [add, predecessors, Std.TreeMap.getD_insert, Std.compare_eq_iff_eq,
          ↓reduceIte, List.mem_cons, Constraint.flow.injEq, and_true]
        rw [or_assoc, or_left_comm]
      · simp [add, predecessors, Std.TreeMap.getD_insert, h, Ne.symm h]
    | _ => simp [add]

theorem mem_predecessors (p : Problem n RowType) (x y : Fin n) :
    x ∈ predecessors (index p) y ↔ .flow x y ∈ p := by
  rw [index, mem_fold]
  simp [predecessors]

private theorem reverse_path {f g : Fin n → List (Fin n)}
    (back : ∀ x y, y ∈ f x → x ∈ g y) {x y : Fin n}
    (path : FiniteWorklist.Path f x y) : FiniteWorklist.Path g y x := by
  induction path with
  | nil => exact .nil _
  | cons edge _ ih => exact ih.append (.cons (back _ _ edge) (.nil _))

theorem path_iff (p : Problem n RowType) (x y : Fin n) :
    FiniteWorklist.Path (predecessors (index p)) y x ↔ Reaches p x y := by
  constructor <;> apply reverse_path <;> simp [mem_predecessors]

/-- Discard visited vertices before spending one unit of capacity.
Both this scan and the worklist use structural tail recursion. -/
private def fresh (seen : Std.TreeSet (Fin n)) : List (Fin n) → Option (Fin n × List (Fin n))
  | [] => none
  | x :: pending =>
    if x ∈ seen then fresh seen pending else some (x, pending)

def explore (idx : Index n) : Nat → Std.TreeSet (Fin n) → List (Fin n) → Std.TreeSet (Fin n)
  | 0, seen, _ => seen
  | k + 1, seen, pending =>
    match fresh seen pending with
    | none => seen
    | some (x, rest) => explore idx k (seen.insert x) (predecessors idx x ++ rest)

private theorem explore_cons (idx : Index n) (k : Nat) (seen : Std.TreeSet (Fin n))
    (x : Fin n) (pending : List (Fin n)) :
    explore idx (k + 1) seen (x :: pending) =
      if x ∈ seen then explore idx (k + 1) seen pending
      else explore idx k (seen.insert x) (predecessors idx x ++ pending) := by
  rw [explore, fresh]
  by_cases h : x ∈ seen <;> simp only [h, ↓reduceIte] <;> rfl

private theorem explore_exact (idx : Index n) (k : Nat)
    (seen : Std.TreeSet (Fin n)) (visited pending : List (Fin n))
    (ok : ∀ x, x ∈ seen ↔ x ∈ visited) (i : Fin n) :
    i ∈ explore idx k seen pending ↔
      i ∈ FiniteWorklist.explore (predecessors idx) k visited pending := by
  induction k generalizing seen visited pending with
  | zero => rw [explore]; exact ok i
  | succ k ih =>
    induction pending with
    | nil => rw [explore]; exact ok i
    | cons x xs tail =>
      rw [explore_cons, FiniteWorklist.explore_cons]
      by_cases h : x ∈ seen
      · rw [ite_eq_left h, ite_eq_left ((ok x).mp h)]
        exact tail
      · rw [ite_eq_right h, ite_eq_right (mt (ok x).mpr h)]
        apply ih
        intro j
        rw [Std.TreeSet.mem_insert, Std.compare_eq_iff_eq, ok, List.mem_cons, eq_comm (a := x)]

def ancestors (idx : Index n) (y : Fin n) : Std.TreeSet (Fin n) :=
  explore idx n ∅ [y]

theorem mem_ancestors (p : Problem n RowType) (x y : Fin n) :
    x ∈ ancestors (index p) y ↔ Reaches p x y := by
  rw [ancestors, explore_exact _ _ _ [] _ (by simp), ← path_iff]
  exact FiniteWorklist.reachable_exact _ n (List.finRange n) (by simp) (by simp) y x

/-- Bind `prepare p` once outside the query loop. Macro inlining keeps the
seed and predecessor indices in this outer scope when Lean expands the returned
function. Without seeds, every target has the bottom type. -/
@[macro_inline] def prepare (p : Problem n RowType) : Valuation n RowType :=
  let entries := seeds p
  let buckets := SeedIndex.build entries
  let idx := if entries.isEmpty then ∅ else index p
  fun target =>
    if entries.isEmpty then .bottom
    else
      let seen := ancestors idx target
      joinTypes (SeedIndex.select buckets seen)

theorem prepare_eq (p : Problem n RowType) : prepare p = least p := by
  funext target
  unfold prepare
  split
  · rename_i h
    simp only [least, lowerTypes, List.isEmpty_iff.mp h, List.filterMap_nil, joinTypes]
  · simp only [least, lowerTypes, SeedIndex.select_build]
    congr 2
    funext entry
    by_cases h : Reaches p entry.2 target
    · rw [ite_eq_left ((mem_ancestors p _ _).mpr h), ite_eq_left ((reachable_exact p _ _).mpr h)]
    · rw [ite_eq_right (mt (mem_ancestors p _ _).mp h), ite_eq_right (mt (reachable_exact p _ _).mp h)]

end Yulang.ValueBounds.Reverse
