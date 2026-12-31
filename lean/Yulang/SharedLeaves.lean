import Std

/-! Project the shape capture of shared ports to its leaf observations.
A finite set of unvisited port IDs is represented by a duplicate-free list
(initially `List.range n`). The head of the pending list is the next pop.
`none` denotes a leaf. Even an empty product is a `some` node. -/
namespace Yulang.UnifiedInference.SharedLeaves

variable {α : Type}

/-- A shape carries its children in push order, and any extra observations,
including rows, open widths and declarations. -/
def capture (read : Nat → Option (List Nat × α)) (free pending : List Nat) :
    List Nat × List (Nat × α) :=
  match pending with
  | [] => ([], [])
  | i :: rest =>
    if _h : i ∈ free then
      match read i with
      | none =>
        let xs := capture read (free.erase i) rest
        (i :: xs.1, xs.2)
      | some (children, data) =>
        let xs := capture read (free.erase i) (children.reverse ++ rest)
        (xs.1, (i, data) :: xs.2)
    else capture read free rest
termination_by (free.length, pending.length)
decreasing_by
  all_goals first
    | exact Prod.Lex.right _ (by simp)
    | apply Prod.Lex.left
      rw [List.length_erase_of_mem _h]
      have := List.length_pos_of_mem _h
      omega

/-- Only demand the children of a visited port. -/
def leaves (children : Nat → Option (List Nat)) (free pending : List Nat) : List Nat :=
  match pending with
  | [] => []
  | i :: rest =>
    if _h : i ∈ free then
      match children i with
      | none => i :: leaves children (free.erase i) rest
      | some xs => leaves children (free.erase i) (xs.reverse ++ rest)
    else leaves children free rest
termination_by (free.length, pending.length)
decreasing_by
  all_goals first
    | exact Prod.Lex.right _ (by simp)
    | apply Prod.Lex.left
      rw [List.length_erase_of_mem _h]
      have := List.length_pos_of_mem _h
      omega

/-- No acyclicity, reachability or root uniqueness assumptions are needed.
The equality includes the exact order of all observations. -/
theorem leaves_eq (read : Nat → Option (List Nat × α)) (children : Nat → Option (List Nat))
    (same : ∀ i, children i = (read i).map Prod.fst) (free pending : List Nat) :
    leaves children free pending = (capture read free pending).1 := by
  induction free, pending using capture.induct read with
  | case1 => rw [leaves, capture]
  | case2 | case3 | case4 =>
    rw [leaves, capture]
    simp_all

end Yulang.UnifiedInference.SharedLeaves
