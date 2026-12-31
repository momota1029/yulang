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

-- The concrete dense version starts with n copies of a word. Both the
-- initial exceptions and the private writes are in chronological order.
private def view (xs : Vector Int64 n) : Bank n := fun i => xs[i.val]

private def write (xs : Vector Int64 n) (p : Patch n) : Vector Int64 n :=
  xs.set p.1.val p.2 p.1.isLt

private theorem replay (xs : Vector Int64 n) (edits : List (Patch n)) :
    view (edits.foldl write xs) = flush (view xs) edits.reverse := by
  induction edits generalizing xs with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨j, x⟩
    rw [List.foldl_cons, ih, List.reverse_cons, spill]
    congr 1
    funext i
    simp only [view, write, Vector.getElem_set, flush, Fin.val_inj, eq_comm]

theorem fillRead (x : Int64) (earlier later : List (Patch n)) (i : Fin n) :
    read (fun j => read (fun _ => x) j earlier.reverse) i later.reverse =
    ((earlier ++ later).foldl write (Vector.replicate n x))[i.val] := by
  change _ = view _ i
  have init : view (Vector.replicate n x) = fun _ => x := by
    funext j
    simp [view]
  rw [replay, init, List.reverse_append, spill, lookup]
  simp only [lookup]

#print axioms fillRead
#print axioms lookup
#print axioms spill
#print axioms ordered
end Yulang.LoopMemory.Overlay
