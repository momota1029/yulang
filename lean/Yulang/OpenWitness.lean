import Yulang.OpenErase

/-!
# Looking for one typing of a closed pure clause

Every local slot is existential. If the necessary lower assignment
falls short, feed the structured producers to the variables that
consume them and recheck the whole plan. A positive answer certifies
a typing, without claiming minimality for this extra witness.
-/

namespace Yulang.OpenGraph

open Inference SignedStructural ConstraintNormalForm

variable {m d : Nat} {K : Type}
local notation "V" => Fin m → Ty d K
local notation "R" => Fin m → Directed.Row d K

def typeAtoms (atoms : List (Atom (Fin m))) : TypeConstraintGraph.Problem m :=
  atoms.filterMap fun
    | .tyLe a b => some (a, b)
    | .rowLe .. => none

theorem typeAtoms_exact (atoms : List (Atom (Fin m))) (v : V) :
    TypeConstraintGraph.Holds (model d K) (fun _ => []) v (typeAtoms atoms) ↔
      All (model d K) (assign (fun _ => []) v) atoms := by
  induction atoms with
  | nil =>
    exact iff_of_true (TypeConstraintGraph.holds_nil (model d K) (fun _ => []) v) (all_nil _ _)
  | cons a atoms ih =>
    rw [All, List.forall_mem_cons]
    cases a with
    | tyLe a b =>
      change TypeConstraintGraph.Holds (model d K) _ v ((a, b) :: typeAtoms atoms) ↔ _
      rw [TypeConstraintGraph.holds_cons (model d K) (fun _ => []) v (a, b) (typeAtoms atoms), ih]
      rfl
    | rowLe a b =>
      rw [Atom.Holds, row_empty, row_empty]
      refine ih.trans (and_iff_right ?_).symm
      exact row_refl _

private def lookup (v : V) (table : Std.TreeMap (Fin m) (Ty d K)) (i : Fin m) : Ty d K :=
  match table[i]? with
  | some t => t
  | none => v i

/-- Producers precede enclosing products and tags in the generator.
Let later jobs see earlier updates. Each job reads one snapshot and
shares its join across all consumers. No convergence assumption is used. -/
@[macro_inline] def propose (r : R) (v : V) (s : Plan m) : V :=
  let table := s.guards.foldl (fun (acc : Std.TreeMap (Fin m) (Ty d K)) j =>
    if j.right.any (fun | .var _ => true | _ => false) then
      let t := ValueBounds.joinTypes (j.left.map (splitValue r (lookup v acc)))
      j.right.foldl (fun values x =>
        match x with
        | .var i => values.alter i fun prev => some (.union (prev.getD (v i)) t)
        | _ => values) acc
    else acc) ∅
  lookup v table

variable [DecidableEq K]

def Plan.check (r : R) (v : V) (s : Plan m) : Bool :=
  s.rows.all (Rows.check r) && s.bounds.all (Job.check r v) && s.guards.all (Job.check r v)

theorem Plan.check_exact (r : R) (v : V) (s : Plan m) :
    s.check r v = true ↔ s.holds (assign r v) := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, Rows.check_exact r v, Job.check_exact,
    holds, and_assoc]
  rfl

namespace Witness

abbrev Closed := Clause (Option Empty)

def problem (c : Closed) := typeAtoms c.pack

def empty (d : Nat) (K : Type) {n : Nat} : Fin n → Directed.Row d K := fun _ => []

omit [DecidableEq K] in
theorem plan_exact (c : Closed) (v : Fin (c.locals + 1) → Ty d K) :
    (pack (problem c)).holds (assign (empty d K) v) ↔
      All (model d K) (assign (empty d K) v) c.pack := by
  rw [pack_eq, Tree.plan_exact, compile_exact]
  exact typeAtoms_exact c.pack v

end Witness
end Yulang.OpenGraph
