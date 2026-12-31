import Yulang.DemandDagEarlier

/-!
# One row demand per register

Known rows, slots and joins preserve the requested allowance at all
register references. A boundary or mask can change that allowance.
On a graph of uniform footprints the same row therefore suffices at
every reachable register, irrespective of the number of paths to it.
-/
namespace Yulang.Demand.Interface.Dag

variable {d m : Nat} {K ι : Type}
local notation "F" => Footprint (ι ⊕ Nat) d K
local notation "D" => List (Nat × Need d K)

def Uniform : F → Prop
  | .known _ | .slot _ => True
  | .join p q => Uniform p ∧ Uniform q
  | .wrap _ _ | .mask _ _ => False

theorem Uniform.combine [DecidableEq ι] {f g : F} (h : Uniform f) (j : Uniform g) :
    Uniform (f.combine g) := by
  unfold Footprint.combine
  split
  · exact j
  · exact h
  · split
    · exact h
    · exact ⟨h, j⟩
  · exact ⟨h, j⟩

def rowBudget (m : Nat) (r : Directed.Row d K) : D :=
  (List.range m).map fun i => (i, Need.row r)

theorem rowBudget_length (m : Nat) (r : Directed.Row d K) : (rowBudget m r).length = m := by
  simp [rowBudget]

theorem mem_rowBudget {r : Directed.Row d K} {i : Nat} {x : Need d K} :
    (i, x) ∈ rowBudget m r ↔ i < m ∧ x = .row r := by
  simp only [rowBudget, List.mem_map, List.mem_range, Prod.mk.injEq]
  exact ⟨fun ⟨_, lt, rfl, eq⟩ => ⟨lt, eq.symm⟩, fun ⟨lt, eq⟩ => ⟨i, lt, rfl, eq.symm⟩⟩

variable [DecidableEq K]

theorem Uniform.requires {f : F} (h : Uniform f) (r : Directed.Row d K) :
    Requires (f.test r) (fun _ a => a = Need.row r) := by
  induction f with
  | known s =>
    rw [Footprint.test]
    split <;> intro i x mem <;> simp at mem
  | slot i =>
    cases i with
    | inl i =>
      intro j x mem
      cases x <;> simp [Footprint.test, Need.atReg] at mem
    | inr i => exact (Budget.requires_reg (i := i) (x := .row r)).mpr rfl
  | join p q l s => exact Budget.requires_both.mpr ⟨l h.1, s h.2⟩
  | wrap | mask => exact False.elim h

variable {lookup : Nat → Option (Port (ι ⊕ Nat) d K)} {f : Footprint (ι ⊕ Nat) d K}

theorem row_budget (scope : ∀ i p, lookup i = some p → Earlier i p ∧ Uniform p.fx)
    (early : EarlierFx m f) (uniform : Uniform f) (r : Directed.Row d K) :
    ∃ B : D, B.length ≤ m ∧ Requires (f.test r) (fun i x => (i, x) ∈ B) ∧
      ∀ i x, (i, x) ∈ B → ∀ p, lookup i = some p →
        Requires (Need.project x p) (fun j y => (j, y) ∈ B) := by
  refine ⟨rowBudget m r, Nat.le_of_eq (rowBudget_length m r), ?_, ?_⟩
  · intro i x mem
    exact mem_rowBudget.mpr ⟨early.requires r i x mem, uniform.requires r i x mem⟩
  · intro i x inB p found
    obtain ⟨lt, rfl⟩ := mem_rowBudget.mp inB
    obtain ⟨old, same⟩ := scope i p found
    intro j y mem
    exact mem_rowBudget.mpr ⟨Nat.lt_trans (old.2.requires r j y mem) lt, same.requires r j y mem⟩

end Yulang.Demand.Interface.Dag
