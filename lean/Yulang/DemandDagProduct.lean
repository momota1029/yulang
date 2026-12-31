import Yulang.DemandDagFixed
import Yulang.DemandDagPolarOutput
import Yulang.DemandDagRows

/-!
# Register expansions for a fixed input and a single output target

Each register needs at most one test per target value node. When every
footprint preserves the requested row, one additional test per register
covers the entire effect projection. Both counts include alternatives
and unsuccessful answers. They exclude preparing the graph, checking
the guard and the cost of each comparison.
-/
namespace Yulang.Demand.Interface.Dag

open RecursiveEffects SignedStructural
open Inference (Comp)
open StructuralDecisions (nodes)

variable {d k : Nat} {K Op : Type}

private theorem requires_conj {p q : Circuit (Test (Fin k ⊕ Nat) d K)}
    {f : Nat → Need d K → Prop} (l : Requires p f) (r : Requires q f) :
    Requires (p.conj q) f := by
  unfold Circuit.conj
  split
  · intro i x h; simp at h
  · intro i x h; simp at h
  · exact r
  · exact l
  · exact Budget.requires_both.mpr ⟨l, r⟩

variable [DecidableEq K] {s : Op → Signature (model d K) K}
  {ctx : Locals (Comp (model d K))} {x : Expr Op K (Fin d)} {g : Graph k d K}
  {w : Fin k → Comp (model d K)} {t : Ty d K} {r : Directed.Row d K}
  {ans : Bool} {n : Nat}

/-- Without fixing any input, the direction of the target suffices.
Packing may already have imposed some of these requirements. -/
theorem Represents.open_work_le (ok : Represents s ctx x g) (pol : Polar false t)
    {q : Circuit (Test (Fin k) d K)} (hit : g.project (g.port.out.test t) = some (q,n)) :
    n ≤ Interface.Scale.visits x * nodes t := by
  obtain ⟨B, size, cover, closed⟩ := polar_budget ok.earlier ok.root.1 pol
  obtain ⟨⟨r, state, work⟩, walked, eq⟩ := Option.bind_eq_some_iff.mp hit
  cases eq
  have paid := (Budget.discharge_progress closed cover walked).pays
  calc
    n ≤ remaining B g.assumed := Nat.le_trans (Nat.le_add_right _ _) paid
    _ ≤ B.length := List.length_filter_le _ _
    _ ≤ g.arena.size * nodes t := size
    _ ≤ Interface.Scale.visits x * nodes t := Nat.mul_le_mul_right _ ok.size_le

/-- The value projection has the product bound even on graphs with
boundary crossings and handler masks. -/
theorem Represents.value_work_le (ok : Represents s ctx x g)
    (hit : evaluateFrom g.arena.lookup g.arena.size w (g.port.out.test t) g.assumed =
      some (ans, n)) :
    n ≤ Interface.Scale.visits x * nodes t := by
  obtain ⟨B, size, cover, closed⟩ := value_budget ok.earlier ok.root.1 t
  have paid := evaluateFrom_work_le B cover closed (fun i p h => (ok.earlier i p h).requires) hit
  calc
    n ≤ remaining B g.assumed := paid
    _ ≤ B.length := List.length_filter_le _ _
    _ ≤ g.arena.size * nodes t := size
    _ ≤ Interface.Scale.visits x * nodes t := Nat.mul_le_mul_right _ ok.size_le

theorem Represents.output_work_le (ok : Represents s ctx x g)
    (uniform : Uniform g.port.fx) (rows : ∀ i p, g.arena.lookup i = some p → Uniform p.fx)
    (hit : g.measure w (.atom (t,r)) = some (ans,n)) :
    n ≤ Interface.Scale.visits x * (nodes t + 1) := by
  obtain ⟨V, vs, vc, vd⟩ := value_budget ok.earlier ok.root.1 t
  obtain ⟨R, rs, rc, rd⟩ := row_budget (lookup := g.arena.lookup)
    (fun i p h => ⟨ok.earlier i p h, rows i p h⟩) ok.root.2 uniform r
  have cover : Requires (g.port.test (t,r)) (fun i a => (i,a) ∈ V ++ R) :=
    requires_conj (fun i a h => List.mem_append.mpr (.inl (vc i a h)))
      (fun i a h => List.mem_append.mpr (.inr (rc i a h)))
  have closed : ∀ i a, (i,a) ∈ V ++ R → ∀ p, g.arena.lookup i = some p →
      Requires (Need.project a p) (fun j y => (j,y) ∈ V ++ R) := by
    intro i a mem p get j y dep
    apply List.mem_append.mpr
    exact (List.mem_append.mp mem).imp
      (fun h => vd i a h p get j y dep) (fun h => rd i a h p get j y dep)
  calc
    n ≤ remaining (V ++ R) g.assumed := ok.measure_le (q := .atom (t,r)) (V ++ R) cover closed hit
    _ ≤ (V ++ R).length := List.length_filter_le _ _
    _ ≤ g.arena.size * (nodes t + 1) := by
      rw [List.length_append, Nat.mul_succ]
      exact Nat.add_le_add vs rs
    _ ≤ Interface.Scale.visits x * (nodes t + 1) := Nat.mul_le_mul_right _ ok.size_le

end Yulang.Demand.Interface.Dag
