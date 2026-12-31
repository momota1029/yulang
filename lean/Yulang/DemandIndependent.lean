import Yulang.DemandEliminate

/-!
# Independent positive constraint circuits

Two circuits may mention the same unknowns and still be independent.
The condition is that no lower bound from either side conflicts with
an upper bound from the other along the prescribed flow. Under this
condition two valuations can be merged while preserving every true atom
on its own side. Conversely, independent feasibility for every pair of
circuits supported on those atoms forces exactly the same condition.
-/

namespace Yulang.Demand.Circuit

open Inference (Comp)
open SignedStructural

variable {α : Type}

/-- Left-to-right occurrences, with no concatenation at internal nodes. -/
def atomsAcc : Circuit α → List α → List α
  | .yes, tail | .no, tail => tail
  | .atom a, tail => a :: tail
  | .both p q, tail | .either p q, tail => p.atomsAcc (q.atomsAcc tail)

def atoms (p : Circuit α) : List α := p.atomsAcc []

theorem atomsAcc_eq (p : Circuit α) (tail : List α) :
    p.atomsAcc tail = p.atoms ++ tail := by
  unfold atoms
  induction p generalizing tail with
  | yes | no | atom => simp [atomsAcc]
  | both p q hp hq | either p q hp hq =>
    rw [atomsAcc, atomsAcc, hp, hp (q.atomsAcc []), hq tail, List.append_assoc]

@[simp] theorem atoms_yes : (yes : Circuit α).atoms = [] := rfl
@[simp] theorem atoms_no : (no : Circuit α).atoms = [] := rfl
@[simp] theorem atoms_atom (a : α) : (atom a).atoms = [a] := rfl

@[simp] theorem atoms_both (p q : Circuit α) :
    (both p q).atoms = p.atoms ++ q.atoms := atomsAcc_eq p q.atoms

@[simp] theorem atoms_either (p q : Circuit α) :
    (either p q).atoms = p.atoms ++ q.atoms := atomsAcc_eq p q.atoms

@[simp] theorem atoms_length (p : Circuit α) : p.atoms.length = p.atomCount := by
  induction p <;> simp_all [atomCount]

/-- Truth only needs to be preserved on the atoms of the circuit. -/
theorem holds_of_atoms {p : Circuit α} {R S : α → Prop}
    (h : ∀ a ∈ p.atoms, R a → S a) (sat : p.Holds R) : p.Holds S := by
  induction p with
  | yes => trivial
  | no => contradiction
  | atom a => exact h a List.mem_cons_self sat
  | both p q hp hq =>
    rw [atoms_both, List.forall_mem_append] at h
    exact ⟨hp h.1 sat.1, hq h.2 sat.2⟩
  | either p q hp hq =>
    rw [atoms_either, List.forall_mem_append] at h
    exact Or.imp (hp h.1) (hq h.2) sat

variable {d : Nat} {K ι : Type}
local notation "C" => Comp (model d K)
local notation "B" => Bound ι C

def Feasible (g : Flow ι) (p : Circuit B) : Prop :=
  ∃ v, g.Respects v ∧ p.Holds (Bound.Holds v)

variable [DecidableEq K]

def Apart (g : Flow ι) (p q : Circuit B) : Prop :=
  ∀ a ∈ p.atoms, ∀ b ∈ q.atoms,
    Bound.compatible g a b = true ∧ Bound.compatible g b a = true

variable {g : Flow ι} {p q r : Circuit (Bound ι (Comp (model d K)))}

theorem Apart.symm (h : Apart g p q) : Apart g q p :=
  fun b hb a ha => (h a ha b hb).symm

theorem apart_both_left : Apart g (.both p q) r ↔ Apart g p r ∧ Apart g q r := by
  rw [Apart, atoms_both, List.forall_mem_append]
  rfl

theorem apart_both_right : Apart g p (.both q r) ↔ Apart g p q ∧ Apart g p r := by
  exact (Iff.intro Apart.symm Apart.symm).trans (apart_both_left.trans
    (and_congr (Iff.intro Apart.symm Apart.symm) (Iff.intro Apart.symm Apart.symm)))

private def satisfied (v : ι → C) : B → Bool
  | .lo i a => checkComp a (v i)
  | .hi i a => checkComp (v i) a

private theorem satisfied_iff (v : ι → C) (a : B) :
    satisfied v a = true ↔ Bound.Holds v a := by
  cases a <;> simp [satisfied, Bound.Holds]

/-- Merge two solutions without first committing to a branch of a disjunction. -/
theorem merge_valuations (h : Apart g p q) {v w : ι → C}
    (hv : g.Respects v) (hw : g.Respects w) :
    ∃ u, g.Respects u ∧ (∀ a ∈ p.atoms, Bound.Holds v a → Bound.Holds u a) ∧
      (∀ b ∈ q.atoms, Bound.Holds w b → Bound.Holds u b) := by
  let xs := p.atoms.filter (satisfied v)
  let ys := q.atoms.filter (satisfied w)
  have good : ∀ a ∈ xs ++ ys, ∀ b ∈ xs ++ ys, Bound.compatible g a b = true := by
    intro a ha b hb
    simp only [xs, ys, List.mem_append, List.mem_filter, satisfied_iff] at ha hb
    rcases ha with ⟨ha, va⟩ | ⟨ha, wa⟩ <;> rcases hb with ⟨hb, vb⟩ | ⟨hb, wb⟩
    · exact Bound.compatible_of g hv va vb
    · exact (h a ha b hb).1
    · exact (h b hb a ha).2
    · exact Bound.compatible_of g hw wa wb
  obtain ⟨u, flow, all⟩ := (Bound.eliminate ..).mpr good
  rw [List.forall_mem_append] at all
  exact ⟨u, flow, fun a ha va => all.1 a (List.mem_filter.mpr ⟨ha, (satisfied_iff ..).mpr va⟩),
    fun b hb wb => all.2 b (List.mem_filter.mpr ⟨hb, (satisfied_iff ..).mpr wb⟩)⟩

theorem independent (h : Apart g p q) :
    Feasible g (.both p q) ↔ Feasible g p ∧ Feasible g q := by
  constructor
  · rintro ⟨v, hv, hp, hq⟩
    exact ⟨⟨v, hv, hp⟩, ⟨v, hv, hq⟩⟩
  · rintro ⟨⟨v, hv, hp⟩, ⟨w, hw, hq⟩⟩
    obtain ⟨u, flow, left, right⟩ := merge_valuations h hv hw
    exact ⟨u, flow, holds_of_atoms left hp, holds_of_atoms right hq⟩

omit [DecidableEq K] in
theorem feasible_atom (g : Flow ι) (a : B) : Feasible g (.atom a) := by
  cases a with
  | lo i c | hi i c =>
    exact ⟨fun _ => c, fun _ _ _ => ⟨.refl _, row_refl _⟩, .refl _, row_refl _⟩

/-- This converse ranges over all supported circuits. For just one fixed
pair of formulas, a conflicting atom might occur in an unused alternative. -/
theorem atom_sets_iff (g : Flow ι) (xs ys : List B) :
    (∀ a ∈ xs, ∀ b ∈ ys, Bound.compatible g a b = true ∧ Bound.compatible g b a = true) ↔
    ∀ p q : Circuit B, p.atoms ⊆ xs → q.atoms ⊆ ys →
      (Feasible g (.both p q) ↔ Feasible g p ∧ Feasible g q) := by
  constructor
  · intro h p q hp hq
    exact independent fun a ha b hb => h a (hp ha) b (hq hb)
  · intro h a ha b hb
    have test := h (.atom a) (.atom b) (by simpa) (by simpa)
    obtain ⟨v, flow, va, vb⟩ := test.mpr ⟨feasible_atom g a, feasible_atom g b⟩
    exact ⟨Bound.compatible_of g flow va vb, Bound.compatible_of g flow vb va⟩

theorem apart_iff (g : Flow ι) (p q : Circuit B) :
    Apart g p q ↔ ∀ x y : Circuit B, x.atoms ⊆ p.atoms → y.atoms ⊆ q.atoms →
      (Feasible g (.both x y) ↔ Feasible g x ∧ Feasible g y) :=
  atom_sets_iff g p.atoms q.atoms

end Yulang.Demand.Circuit
