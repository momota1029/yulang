import Std

/-! Each width solver observes the list of successors at a source.
Projection scans a short list. A table is built by appending targets.
The theorem allows parallel edges in arbitrary order. -/
namespace Yuami.Forward

abbrev Edge := Nat × Nat
abbrev Table := Nat → List Nat

def push (table : Table) (edge : Edge) : Table :=
  fun i => if edge.1 = i then table i ++ [edge.2] else table i

def scan (edges : List Edge) (i : Nat) :=
  edges.filterMap (fun e => if e.1 = i then some e.2 else none)

theorem append (edges : List Edge) (t : Table) (i : Nat) :
    edges.foldl push t i = t i ++ scan edges i := by
  induction edges generalizing t with
  | nil => simp [scan]
  | cons e es ih =>
    rw [List.foldl_cons, ih]
    by_cases h : e.1 = i <;> simp [push, scan, h]

theorem promote (front suffix : List Edge) (i : Nat) :
    suffix.foldl push (front.foldl push (fun _ => [])) i =
      scan (front ++ suffix) i := by
  rw [← List.foldl_append, append]
  exact List.nil_append _

#print axioms promote
end Yuami.Forward
