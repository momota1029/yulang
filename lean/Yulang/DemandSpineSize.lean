import Yulang.DemandSpineGoals

/-!
# Size of curried demand decomposition

Count the type tree stored at each atom as well as the circuit structure.
An input keeps its whole subtree in one atom. Its arrow node pays for the
conjunction, and only its result is decomposed further. The bound does
not multiply by the arity. Like `StructuralDecisions.nodes`, it counts
type constructors, without charging for the contents of signed rows.
-/

namespace Yulang.Demand.Spine

open SignedStructural
open Inference (Comp)
open StructuralDecisions (nodes)

variable {d n : Nat} {K α : Type}
local notation "C" => Comp (model d K)

/-- Replace the unit cost of an atom by the size of its payload. -/
def weighted (size : α → Nat) : Circuit α → Nat
  | .yes | .no => 1
  | .atom a => size a
  | .both p q | .either p q => 1 + weighted size p + weighted size q

def goalNodes : Goal n C → Nat
  | .inl (_, c) | .inr c => nodes c.1

private theorem nodeCount_le (size : α → Nat) (pos : ∀ a, 1 ≤ size a) (p : Circuit α) :
    p.nodeCount ≤ weighted size p := by
  induction p with
  | atom a => exact pos a
  | _ => simp only [Circuit.nodeCount, weighted] <;> omega

private theorem atoms_le (p : Circuit α) : 2 * p.atomCount ≤ p.nodeCount + 1 := by
  induction p <;> simp only [Circuit.nodeCount, Circuit.atomCount] <;> omega

private theorem goalNodes_pos (a : Goal n C) : 1 ≤ goalNodes a := by
  have positive (t : Ty d K) : 1 ≤ nodes t := by
    cases t <;> simp only [nodes] <;> omega
  rcases a with ⟨_, c⟩ | c <;> exact positive c.1

/-- Even counting the subtrees retained by atoms, decomposition cannot
increase the number of type constructors and circuit nodes combined. -/
theorem describe_weighted (k : Nat) (h : k ≤ n) (c : C) :
    weighted goalNodes (describe k h c) ≤ nodes c.1 := by
  induction k generalizing c with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [describe]
    generalize c.1 = t
    induction t with
    | arrow a r b u =>
      exact Nat.add_le_add_left (ih (Nat.le_of_succ_le h) (b, u)) (1 + nodes a)
    | _ =>
      simp only [arrowCircuit, Circuit.subst, weighted, nodes]
      omega

theorem describe_size_le (k : Nat) (h : k ≤ n) (c : C) :
    (describe k h c).nodeCount ≤ nodes c.1 :=
  Nat.le_trans (nodeCount_le _ goalNodes_pos _) (describe_weighted k h c)

theorem describe_atoms_le (k : Nat) (h : k ≤ n) (c : C) :
    2 * (describe k h c).atomCount ≤ nodes c.1 + 1 :=
  Nat.le_trans (atoms_le _) (Nat.add_le_add_right (describe_size_le k h c) 1)

/-- The same accounting covers all uses jointly, including the Boolean
structure of the circuit in which those uses occurred. -/
theorem subst_weighted (k : Nat) (h : k ≤ n) (p : Circuit C) :
    weighted goalNodes (p.subst (describe k h)) ≤ weighted (fun c => nodes c.1) p := by
  induction p with
  | atom a => exact describe_weighted k h a
  | _ => simp only [Circuit.subst, weighted] <;> omega

theorem subst_size_le (k : Nat) (h : k ≤ n) (p : Circuit C) :
    (p.subst (describe k h)).nodeCount ≤ weighted (fun c => nodes c.1) p :=
  Nat.le_trans (nodeCount_le _ goalNodes_pos _) (subst_weighted k h p)

theorem subst_atoms_le (k : Nat) (h : k ≤ n) (p : Circuit C) :
    2 * (p.subst (describe k h)).atomCount ≤ weighted (fun c => nodes c.1) p + 1 :=
  Nat.le_trans (atoms_le _) (Nat.add_le_add_right (subst_size_le k h p) 1)

/-- On a chain of exactly k exposed arrows, no information is discarded.
There is one output atom and one conjunction per input atom. -/
theorem describe_arrow (k : Nat) (h : k ≤ n) (v : Fin k → C) (b : C) :
    weighted goalNodes (describe k h (arrow v b)) = nodes (arrow v b).1 ∧
    (describe k h (arrow v b)).nodeCount = 2 * k + 1 ∧
    (describe k h (arrow v b)).atomCount = k + 1 := by
  induction k with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ k ih =>
    let t := arrow (fun i : Fin k => v i.castSucc) b
    let rest := describe k (Nat.le_of_succ_le h) t
    obtain ⟨hw, hs, ha⟩ := ih (Nat.le_of_succ_le h) (fun i => v i.castSucc)
    change 1 + nodes (v (Fin.last k)).1 + weighted goalNodes rest =
        1 + nodes (v (Fin.last k)).1 + nodes t.1 ∧
      1 + 1 + rest.nodeCount = 2 * (k + 1) + 1 ∧ 1 + rest.atomCount = k + 1 + 1
    refine ⟨congrArg _ hw, ?_, ?_⟩ <;> dsimp [rest, t] <;> omega

/-- Both unweighted inequalities are tight at every arity. -/
theorem describe_tight (d : Nat) (K : Type) (k : Nat) (h : k ≤ n) :
    ∃ c : Comp (model d K), nodes c.1 = 2 * k + 1 ∧
      (describe k h c).nodeCount = nodes c.1 ∧
      2 * (describe k h c).atomCount = nodes c.1 + 1 := by
  let unit : Comp (model d K) := (.base .int, [])
  have size (j : Nat) : nodes (arrow (fun _ : Fin j => unit) unit).1 = 2 * j + 1 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change 1 + 1 + nodes (arrow (fun _ : Fin j => unit) unit).1 = 2 * (j + 1) + 1
      omega
  obtain ⟨_, hs, ha⟩ := describe_arrow k h (fun _ => unit) unit
  refine ⟨_, size k, hs.trans (size k).symm, ?_⟩
  rw [ha, size]
  omega

end Yulang.Demand.Spine
