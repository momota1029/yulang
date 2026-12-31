import Yulang.DemandPorts

/-!
# Symbolic effect rows at a function interface

Projection pushes an allowed row down to each occurrence of a parameter.
A signed boundary acts by its inverse on that row. Masking a key adds
only its zero-weight occurrence to the allowance.
-/

namespace Yulang.Demand.Interface

open Inference (Comp)
open SignedStructural
open StructuralDecisions (signedRowCheck signedRowCheck_exact)

inductive Footprint (ι : Type) (d : Nat) (K : Type) where
  | known (r : Directed.Row d K)
  | slot (i : ι)
  | join (p q : Footprint ι d K)
  | wrap (b : RowInference.Boundary K (Fin d)) (p : Footprint ι d K)
  | mask (key : K) (p : Footprint ι d K)

namespace Footprint

variable {ι K : Type} {d : Nat}

local notation "F" => Footprint ι d K
local notation "C" => Comp (model d K)
local notation "A" => RowInference.signedAlgebra d K

/-- Preserve the empty-row identities and avoid repeating a direct input.
Other operands retain their order, including repeated occurrences. -/
def combine [DecidableEq ι] : F → F → F
  | .known [], q => q
  | p, .known [] => p
  | .slot i, .slot j => if i = j then .slot i else .join (.slot i) (.slot j)
  | p, q => .join p q

variable [DecidableEq K]

def read (v : ι → C) : F → Directed.Row d K
  | .known r => r
  | .slot i => (v i).2
  | .join p q => p.read v ++ q.read v
  | .wrap b p => b.row A (p.read v)
  | .mask key p => (A).residual [key] (p.read v)

def test : F → Directed.Row d K → Circuit (Test ι d K)
  | .known t, r => if signedRowCheck t r then .yes else .no
  | .slot i, r => .atom (.row i r)
  | .join p q, r => .both (p.test r) (q.test r)
  | .wrap b p, r => p.test ((inverse b).row A r)
  | .mask key p, r => p.test (Directed.raw key :: r)

omit [DecidableEq K] in
private theorem join_iff (x y r : Directed.Row d K) :
    RowLe (x ++ y) r ↔ RowLe x r ∧ RowLe y r :=
  ⟨fun h => ⟨fun o ho => h o (row_join_left x y o ho),
    fun o ho => h o (row_join_right x y o ho)⟩,
   fun ⟨left, right⟩ => row_join_least left right⟩

theorem wrap_iff (b : RowInference.Boundary K (Fin d)) (x r : Directed.Row d K) :
    RowLe (b.row A x) r ↔ RowLe x ((inverse b).row A r) := by
  have move {f g : Directed.Occurrence d K → Directed.Occurrence d K}
      (gf : ∀ o, g (f o) = o) (fg : ∀ o, f (g o) = o) :
      RowLe (x.map f) r ↔ RowLe x (r.map g) := by
    constructor
    · intro h o ho
      exact List.mem_map.mpr ⟨f o, h _ (List.mem_map_of_mem ho), gf o⟩
    · intro h o ho
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ho
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (h u hu)
      rw [fg]
      exact hw
  cases b with
  | protect scope m =>
    exact move (Directed.release_protect scope m) (Directed.protect_release scope m)
  | release scope m =>
    exact move (Directed.protect_release scope m) (Directed.release_protect scope m)

theorem test_iff (v : ι → C) (p : F) (r : Directed.Row d K) :
    (p.test r).Holds (Test.Holds v) ↔ RowLe (p.read v) r := by
  induction p generalizing r with
  | known t =>
    rw [test, read, ← signedRowCheck_exact]
    split <;> rename_i h <;> simp [Circuit.Holds, h]
  | slot => rfl
  | join p q hp hq => rw [test, Circuit.Holds, read, hp, hq, join_iff]
  | wrap b p ih => exact (ih _).trans (wrap_iff b _ _).symm
  | mask key p ih => rw [test, read, ih, residual_iff]

theorem combine_iff [DecidableEq ι] (v : ι → C) (p q : F) (r : Directed.Row d K) :
    RowLe ((p.combine q).read v) r ↔ RowLe (p.read v) r ∧ RowLe (q.read v) r := by
  unfold combine
  split
  · exact (and_iff_right (row_bottom _)).symm
  · exact (and_iff_left (row_bottom _)).symm
  · split
    · rename_i eq
      subst_vars
      simp
    · exact join_iff _ _ _
  · exact join_iff _ _ _

omit [DecidableEq K] in
/-- The size of the symbolic row, counting a stored concrete row as one node. -/
def nodeCount : F → Nat
  | .known _ | .slot _ => 1
  | .join p q => 1 + p.nodeCount + q.nodeCount
  | .wrap _ p | .mask _ p => 1 + p.nodeCount

/-- Projecting a row does not duplicate any subcircuit. This counts the
test nodes and excludes the length of the row stored at a leaf. -/
theorem test_size_le (p : F) (r : Directed.Row d K) :
    (p.test r).nodeCount ≤ p.nodeCount := by
  induction p generalizing r with
  | known t =>
    rw [test]
    split <;> exact Nat.le_refl _
  | slot => exact Nat.le_refl _
  | join p q hp hq =>
    rw [test, Circuit.nodeCount, nodeCount]
    exact Nat.add_le_add (Nat.add_le_add_left (hp r) _) (hq r)
  | wrap b p ih =>
    exact Nat.le_trans (ih ((inverse b).row A r)) (Nat.le_add_left _ _)
  | mask key p ih =>
    exact Nat.le_trans (ih (Directed.raw key :: r)) (Nat.le_add_left _ _)

omit [DecidableEq K] in
theorem combine_size_le [DecidableEq ι] (p q : F) :
    (p.combine q).nodeCount ≤ 1 + p.nodeCount + q.nodeCount := by
  unfold combine
  split
  · omega
  · omega
  · split
    · simp [nodeCount]
    · exact Nat.le_refl _
  · exact Nat.le_refl _

end Footprint
end Yulang.Demand.Interface
