import Yulang.DemandPorts

/-!
# Repeated result-directed compilation of the same branch tree

These counts refer to syntax constructors and actual output nodes.
They do not count the size of the row and type stored in an atom or
claim an elapsed-time lower bound.
-/

namespace Yulang.Demand.Interface.Scale

open RecursiveEffects SignedStructural
open Inference (Comp)

variable {Op K : Type} {d k i : Nat}
local notation "M" => model d K
local notation "C" => Comp M
local notation "E" => Expr Op K (Fin d)
local notation "B" => Bound (Fin k) C

def tower (i : Nat) : Nat → E
  | 0 => .var i
  | n + 1 => .branch (.lit .bool) (.var i) (tower i n)

def visits : E → Nat
  | .var _ | .lit _ | .emptyRecord => 1
  | .lam x | .fst x | .snd x | .field _ x | .variant _ x
  | .request _ x | .boundary _ x => 1 + visits x
  | .app x y | .letE x y | .pair x y | .record _ x y | .recordDefault _ x y =>
    1 + visits x + visits y
  | .branch x y z | .handler _ x y z => 1 + visits x + visits y + visits z

theorem visits_tower (i n : Nat) : visits (tower i n : E) = 3 * n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tower, visits, visits, visits, ih]; omega

/-- Count the explicit constructors. An unrestricted hole stops counting,
and neither the tower nor its compiled plan contains such a hole. -/
def planNodes {α : Type} : Plan α → Nat
  | .no | .done _ | .need _ => 1
  | .joint p q => 1 + planNodes p + planNodes q
  | .fork f => 1 + planNodes (f true) + planNodes (f false)

def repeated (j : Fin k) (c : C) : Nat → Circuit B
  | 0 => .atom (.hi j c)
  | n + 1 => .both .yes (.both (.atom (.hi j c)) (repeated j c n))

theorem repeated_nodes (j : Fin k) (c : C) (n : Nat) :
    (repeated j c n).nodeCount = 4 * n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [repeated, Circuit.nodeCount, ih]; omega

variable [DecidableEq K] (s : Op → Signature (model d K) K) (policy : Policy)

private theorem next (ctx : Locals C) (c : C) (i n : Nat) :
    compile s policy (tower i (n + 1)) ctx c =
    .joint (.done []) (.joint (.require i c) (compile s policy (tower i n) ctx c)) := by
  have good : checkComp (Comp.pure M ((M).base .bool)) (.base .bool, c.2) = true :=
    (checkComp_iff ..).mpr ⟨.refl _, row_bottom _⟩
  unfold compile
  rw [tower, compileWith, compileWith, compileWith, good]
  rfl

theorem planNodes_tower (ctx : Locals C) (c : C) (i n : Nat) :
    planNodes (compile s policy (tower i n) ctx c) = 4 * n + 1 := by
  induction n with
  | zero => rw [tower, compile, compileWith]; rfl
  | succ n ih => rw [next, planNodes, planNodes, planNodes, Plan.require, planNodes, ih]; omega

private theorem slot (ctx : Locals C) (c : C) (budget : Nat) (hi : i < k) :
    Plan.reifyMany k ctx (.require i c) budget =
      some (.atom (.hi ⟨i, hi⟩ c), budget) := by
  change (if h : i < k then some (Circuit.atom (Bound.hi (⟨i, h⟩ : Fin k) c))
          else ctx[i - k]?.join.map fun x => if checkComp x c then .yes else .no).map
          (fun q => (q, budget)) = _
  rw [dite_eq_left hi]
  rfl

private theorem joint (k : Nat) (ctx : Locals C) (p q : Plan C) (b : Nat) :
    Plan.reifyMany k ctx (.joint p q) b =
      (Plan.reifyMany k ctx p b).bind fun l =>
        (Plan.reifyMany k ctx q l.2).map fun r => (.both l.1 r.1, r.2) := rfl

theorem reify_tower (ctx : Locals C) (c : C) (budget n : Nat) (hi : i < k) :
    Plan.reifyMany k ctx (compile s policy (tower i n) (List.replicate k none ++ ctx) c)
      budget = some (repeated ⟨i, hi⟩ c n, budget) := by
  induction n with
  | zero =>
    rw [tower, compile, compileWith]
    exact slot ctx c budget hi
  | succ n ih =>
    have guard : Plan.reifyMany k ctx (.done []) budget = some (.yes, budget) := rfl
    rw [next, joint, guard]
    simp only [Option.bind_some, joint, slot ctx c budget hi, ih]
    rfl

theorem reify_tower_nodes (ctx : Locals C) (c : C) (budget n : Nat) (hi : i < k) :
    ∃ p, Plan.reifyMany k ctx (compile s policy (tower i n) (List.replicate k none ++ ctx) c)
      budget = some (p, budget) ∧ p.nodeCount = 4 * n + 1 :=
  ⟨_, reify_tower s policy ctx c budget n hi, repeated_nodes ..⟩

/-- Recompile at every target, including distinct rows and result types.
No circuit is missing and no fork consumes any of the supplied allowance. -/
theorem reify_tower_many (ctx : Locals C) (cs : List C) (budget n : Nat) (hi : i < k) :
    cs.mapM (fun c => Plan.reifyMany k ctx
      (compile s policy (tower i n) (List.replicate k none ++ ctx) c) budget) =
    some (cs.map fun c => (repeated ⟨i, hi⟩ c n, budget)) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.mapM_cons, reify_tower s policy ctx c budget n hi, ih]
    rfl

/-- Sum node counts on the actual outputs of the prior translation. -/
theorem reify_tower_total (ctx : Locals C) (cs : List C) (budget n : Nat) (hi : i < k) :
    (cs.mapM (fun c => Plan.reifyMany k ctx
      (compile s policy (tower i n) (List.replicate k none ++ ctx) c) budget)).map
        (fun results => (results.map fun p => p.1.nodeCount).sum) =
      some (cs.length * (4 * n + 1)) := by
  rw [reify_tower_many s policy ctx cs budget n hi, Option.map_some]
  congr 1
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, repeated_nodes, ih,
      List.length_cons, Nat.succ_mul cs.length, Nat.add_comm]

end Yulang.Demand.Interface.Scale
