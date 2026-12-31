import Yulang.OpenCost
import Yulang.OpenCheck
import Yulang.OpenEdge

/-!
# Factoring a system of type inequalities without assigning its unknowns

The tree stores entire blocks and the row obligations of arrow comparisons.
It is independent of both valuations. The cost counts exposed type nodes
and emitted endpoints, including references to row expressions.
-/

namespace Yulang.OpenGraph

open Inference SignedStructural

inductive Tree (m : Nat) where
  | done
  | block (j : Job m)
  | rows (q : Rows m)
  | both (l r : Tree m)

variable {m d : Nat} {K : Type}
local notation "V" => Fin m → Comp (model d K)
local notation "R" => Fin m → Directed.Row d K

def Tree.holds (ρ : V) : Tree m → Prop
  | .done => True
  | .block j => j.holds ρ
  | .rows q => q.holds ρ
  | .both l r => l.holds ρ ∧ r.holds ρ

def Tree.width : Tree m → Nat
  | .done => 0
  | .block j => if j.flat then j.width else 2 * j.width
  | .rows q => q.width
  | .both l r => l.width + r.width

def factor (j : Job m) : Tree m :=
  match _h : step j with
  | .done => .done
  | .keep block => .block block
  | .one p => factor p
  | .two p q => .both (factor p) (factor q)
  | .arrow a b p q => .both (.rows a) (.both (.rows b) (.both (factor p) (factor q)))
termination_by j.size
decreasing_by
  all_goals first
    | apply one_lt; assumption
    | apply Nat.lt_of_le_of_lt (Nat.le_add_right ..); apply two_lt; assumption
    | apply Nat.lt_of_le_of_lt (Nat.le_add_left ..); apply two_lt; assumption
    | apply Nat.lt_of_le_of_lt (Nat.le_add_right ..); apply arrow_lt; assumption
    | apply Nat.lt_of_le_of_lt (Nat.le_add_left ..); apply arrow_lt; assumption

theorem factor_exact (ρ : V) (j : Job m) : (factor j).holds ρ ↔ j.holds ρ := by
  induction j using factor.induct <;>
    rw [← step_exact ρ, factor.eq_def] <;> split <;> grind only [Tree.holds, Step.holds]

/-- A separate measurement. Factoring itself never evaluates this count. -/
def work (j : Job m) : Nat :=
  j.visits + match _h : step j with
    | .done | .keep _ => 0
    | .one p => work p
    | .two p q | .arrow _ _ p q => work p + work q
termination_by j.size
decreasing_by
  all_goals first
    | apply one_lt; assumption
    | apply Nat.lt_of_le_of_lt (Nat.le_add_right ..); apply two_lt; assumption
    | apply Nat.lt_of_le_of_lt (Nat.le_add_left ..); apply two_lt; assumption
    | apply Nat.lt_of_le_of_lt (Nat.le_add_right ..); apply arrow_lt; assumption
    | apply Nat.lt_of_le_of_lt (Nat.le_add_left ..); apply arrow_lt; assumption

theorem factor_cost (j : Job m) :
    work j ≤ j.size ∧ (factor j).width ≤ 2 * work j := by
  induction j using factor.induct <;>
    rw [factor.eq_def, work.eq_def] <;> split <;>
    grind only [step_cost, Step.ports, Step.children, Tree.width]

def single (c : TyTerm (Fin m) × TyTerm (Fin m)) : Job m := ⟨[c.1], [c.2]⟩

def compile (p : TypeConstraintGraph.Problem m) : Tree m :=
  p.foldr (fun c rest => .both (factor (single c)) rest) .done

theorem compile_exact (r : R) (v : Fin m → Ty d K) (p : TypeConstraintGraph.Problem m) :
    (compile p).holds (assign r v) ↔ TypeConstraintGraph.Holds (model d K) r v p := by
  induction p with
  | nil => exact iff_of_true trivial (TypeConstraintGraph.holds_nil (model d K) r v)
  | cons c p ih =>
    rw [TypeConstraintGraph.holds_cons (model d K) r v c p]
    change ((factor (single c)).holds (assign r v) ∧ (compile p).holds (assign r v)) ↔ _
    rw [factor_exact, ih]
    simp only [single, Job.holds, Cross, List.forall_mem_singleton]
    rfl

def inputSize (p : TypeConstraintGraph.Problem m) := (p.map fun c => (single c).size).sum
def totalWork (p : TypeConstraintGraph.Problem m) := (p.map fun c => work (single c)).sum

theorem compile_cost (p : TypeConstraintGraph.Problem m) :
    totalWork p ≤ inputSize p ∧ (compile p).width ≤ 2 * totalWork p := by
  induction p with
  | nil => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | cons c p ih =>
    have := factor_cost (single c)
    simp only [totalWork, inputSize, compile, List.map_cons, List.sum_cons, List.foldr_cons,
      Tree.width] at ih ⊢
    omega

variable [DecidableEq K]

def Tree.check (r : R) (v : Fin m → Ty d K) : Tree m → Bool
  | .done => true
  | .block j => j.check r v
  | .rows q => q.check r
  | .both l t => l.check r v && t.check r v

theorem Tree.check_exact (r : R) (v : Fin m → Ty d K) (t : Tree m) :
    t.check r v = true ↔ t.holds (assign r v) := by
  induction t with
  | done => simp [check, holds]
  | block j => exact j.check_exact _ _
  | rows q => exact q.check_exact r v
  | both _ _ left right => rw [check, Bool.and_eq_true, left, right, holds]

theorem check_exact (r : R) (v : Fin m → Ty d K) (p : TypeConstraintGraph.Problem m) :
    (compile p).check r v = true ↔ TypeConstraintGraph.Holds (model d K) r v p :=
  (Tree.check_exact r v _).trans (compile_exact r v p)

end Yulang.OpenGraph
