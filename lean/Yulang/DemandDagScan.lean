import Yulang.DemandDagPrincipal
import Yulang.DemandPolarCost
import Yulang.StructuralDispatchBound

/-!
# Ground comparisons available to a fixed consumer

The guard is evaluated directly on the inputs. The output evaluator
starts with the root demands, then dispatches tests from each missed
register. Include every such path, even if short-circuiting or a cache
hit actually avoids it. The bounds are per ground comparison. The focused
counter describes the alternative used for short circuits. On pure
record-free jobs we also bound both branches of the adaptive route.
-/
namespace Yulang.Demand.Interface.Dag

open SignedStructural StructuralDecisions
open Inference (Comp)
variable {k d : Nat} {K : Type}
local notation "C" => Comp (model d K)
local notation "T" => Ty d K
local notation "A" => Test (Fin k ⊕ Nat) d K

theorem AllOf.member {α : Type} {f : α → Prop} {q : Circuit α}
    (h : AllOf f q) {a : α} (ha : a ∈ q.atoms) : f a := by
  induction q with
  | yes | no => simp at ha
  | atom => obtain rfl := List.mem_singleton.mp ha; exact h
  | both _ _ l r =>
    rw [Circuit.atoms_both, List.mem_append] at ha
    exact ha.elim (l h.1) (r h.2)
  | either => exact False.elim h

variable [DecidableEq K]

inductive Projected (g : Graph k d K) (goals : Circuit C) : Circuit A → Prop where
  | root : Projected g goals (goals.subst g.port.test)
  | expand {q i x p} : Projected g goals q → Need.atReg i x ∈ q.atoms →
      g.arena.lookup i = some p → Projected g goals (x.project p)

variable {g : Graph k d K} {goals : Circuit (Comp (model d K))}
  {q : Circuit (Test (Fin k ⊕ Nat) d K)} {w : Fin k → Comp (model d K)}
  {i : Fin k} {t : Ty d K}

theorem Projected.direction (path : Projected g goals q) (h : AllOf Negative goals) :
    AllOf DemandSide q := by
  induction path with
  | root => exact h.subst fun _ neg => port_demands _ neg
  | @expand _ _ x p _ mem _ ih =>
    have hx := ih.member mem
    cases x with
    | value => exact out_demands p.out hx
    | row => exact fx_demands p.fx _

omit [DecidableEq K] in
theorem Polar.regular {sign : Bool} {a : T} (h : Polar sign a) (pure : Batch.RowFree a) :
    Batch.Regular sign a := by
  induction a generalizing sign with
  | base | top | bottom => trivial
  | record | emptyRecord => exact False.elim pure
  | union _ _ l r | inter _ _ l r => exact ⟨h.1, l h.2.1 pure.1, r h.2.2 pure.2⟩
  | pair _ _ l r => exact ⟨l h.1 pure.1, r h.2 pure.2⟩
  | variant _ _ ih => exact ih h pure
  | arrow _ _ _ _ l r => exact ⟨l h.1 pure.2.2.1, r h.2 pure.2.2.2⟩

def BoundedScan (a b : T) : Prop :=
  let trace := Focus.scan Focus.counted a b
  trace.answer = checkSigned a b ∧ trace.calls ≤ nodes a * nodes b ∧ trace.searches = 0 ∧
    (Batch.RowFree a → Batch.RowFree b →
      Batch.charge a b ≤ 7 + 3 * max 15 (4 * min (nodes a + nodes b) trace.calls))

theorem bounded_scan {a b : T} (p : Polar true a) (n : Polar false b) : BoundedScan a b := by
  obtain ⟨cost, noSearch⟩ := Focus.scan_bound a b p n
  exact ⟨(Focus.counted_exact a b).trans (checkSigned_focus a b).symm, cost, noSearch,
    fun l r => Batch.charge_le (p.regular l) (n.regular r) l r⟩

theorem DirectedGraph.guard_scan (dir : DirectedGraph g) (pos : ∀ j, Positive (w j))
    (mem : Test.value i t ∈ g.guard.atoms) : BoundedScan (w i).1 t :=
  bounded_scan (pos i) (dir.guard.member mem)

theorem Projected.input_scan (path : Projected g goals q) (h : AllOf Negative goals)
    (pos : ∀ j, Positive (w j)) (mem : Test.value (.inl i) t ∈ q.atoms) :
    BoundedScan (w i).1 t :=
  bounded_scan (pos i) ((path.direction h).member mem)

/-- Includes all directly embedded constants in a symbolic producer.
The set overapproximates the constants actually inspected. -/
def Constants {ι : Type} (a : T) : Output ι d K → Prop
  | .known b => a = b
  | .slot _ => False
  | .pair x y | .join x y => Constants a x ∨ Constants a y
  | .tag _ x => Constants a x

omit [DecidableEq K] in
theorem Producer.constant {ι : Type} {o : Output ι d K} {a : T} (h : Producer o)
    (mem : Constants a o) : Polar true a := by
  induction o with
  | known => cases mem; exact h
  | slot => exact False.elim mem
  | pair _ _ l r | join _ _ l r => exact Or.elim mem (l h.1) (r h.2)
  | tag _ _ ih => exact ih h mem

theorem DirectedGraph.root_scan (dir : DirectedGraph g) (h : AllOf Negative goals)
    {c : C} (hc : c ∈ goals.atoms) {a : T} (ha : Constants a g.port.out)
    (ht : t ∈ targets c.1) : BoundedScan a t :=
  bounded_scan (dir.root.constant ha) (Polar.target (h.member hc) ht)

theorem Projected.cell_scan (path : Projected g goals q) (h : AllOf Negative goals)
    (dir : DirectedGraph g) {j u} (mem : Test.value (.inr j) u ∈ q.atoms)
    {p} (lookup : g.arena.lookup j = some p) {a : T} (ha : Constants a p.out)
    (ht : t ∈ targets u) : BoundedScan a t :=
  bounded_scan ((dir.stored j p lookup).constant ha)
    (Polar.target ((path.direction h).member mem) ht)

end Yulang.Demand.Interface.Dag
