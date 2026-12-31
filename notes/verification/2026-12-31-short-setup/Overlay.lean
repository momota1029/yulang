import Std

/-!
One fixed-size vector. Bounds and shape checks precede each access. A journal
records newer writes at the head. An implementation may materialize a prefix
and then perform the remaining writes directly on that private copy.
-/
namespace Yulang.LoopMemory.Overlay

variable {n : Nat}
abbrev Bank (n : Nat) := Fin n → Int64
abbrev Patch (n : Nat) := Fin n × Int64

def read (base : Bank n) (i : Fin n) : List (Patch n) → Int64
  | [] => base i
  | (j, v) :: rest => if i = j then v else read base i rest

def flush (base : Bank n) : List (Patch n) → Bank n
  | [] => base
  | (j, v) :: rest => fun i => if i = j then v else flush base rest i

theorem lookup (base : Bank n) (xs : List (Patch n)) (i : Fin n) :
    read base i xs = flush base xs i := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x; simp [read, flush, ih]

theorem spill (base : Bank n) (earlier later : List (Patch n)) :
    flush base (later ++ earlier) = flush (flush base earlier) later := by
  induction later with
  | nil => rfl
  | cons x xs ih => cases x; simp only [List.cons_append, flush, ih]

theorem ordered (base : Bank n) (writes : List (Patch n)) :
    flush base writes.reverse =
    writes.foldl (fun a x i => if i = x.1 then x.2 else a i) base := by
  induction writes generalizing base with
  | nil => rfl
  | cons x xs ih =>
    cases x
    rw [List.reverse_cons, spill, ih]
    rfl

#print axioms lookup
#print axioms spill
#print axioms ordered
end Yulang.LoopMemory.Overlay
