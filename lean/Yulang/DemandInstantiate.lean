import Yulang.DemandFormSize

/-!
# Instantiation with every input known

The guard can fail before a result test is constructed. A successful
guard only leaves the two projections of the requested result.
-/
namespace Yulang.Demand.Interface

open RecursiveEffects SignedStructural
open Inference (Comp)

variable {d : Nat} {ι K Op : Type}
local notation "M" => model d K
local notation "V" => rowView d K
local notation "A" => RowInference.signedAlgebra d K
local notation "C" => Comp M
local notation "E" => Expr Op K (Fin d)
local notation "P" => Port ι d K
local notation "F" => Form ι d K

open StructuralDecisions (nodes)

variable [DecidableEq K]

def Form.instantiate (p : F) (v : ι → C) (c : C) : Bool :=
  p.guard.eval (Test.check v) && (p.port.test c).eval (Test.check v)

private theorem eval_iff (v : ι → C) (q : Circuit (Test ι d K)) :
    q.eval (Test.check v) = true ↔ q.Holds (Test.Holds v) := by
  rw [Circuit.eval_iff]
  have eq : (fun a => Test.check v a = true) = Test.Holds v :=
    funext fun a => propext (Test.check_iff v a)
  rw [eq]

theorem Form.instantiate_iff {s : Op → Signature M K} {Γ : List (Binding M Op K (Fin d))}
    {p : F} {v : ι → C} {e : E} (h : Exact s Γ v e p) (c : C) :
    p.instantiate v c = true ↔ Typing M V s Γ e c := by
  rw [instantiate, Bool.and_eq_true, eval_iff, eval_iff, Port.test_iff, h]

def Form.measure (p : F) (v : ι → C) (c : C) : Bool × Nat :=
  let (ok, n) := p.guard.measure (Test.check v)
  if ok then
    let (out, m) := (p.port.test c).measure (Test.check v)
    (out, n + m)
  else (false, n)

theorem Form.measure_exact (p : F) (v : ι → C) (c : C) :
    (p.measure v c).1 = p.instantiate v c ∧
    (p.measure v c).2 ≤ p.guard.atomCount + (p.port.test c).atomCount := by
  have first := Circuit.measure_exact (Test.check v) p.guard
  have second := Circuit.measure_exact (Test.check v) (p.port.test c)
  simp only [measure, instantiate, ← first.1, ← second.1]
  cases (p.guard.measure (Test.check v)).1 <;> simp <;> omega

theorem Form.measure_le (p : F) (v : ι → C) (c : C) :
    (p.measure v c).2 ≤ p.guard.atomCount +
      (2 + p.port.out.width * nodes c.1 + p.port.fx.nodeCount) / 2 := by
  have leaves (q : Circuit (Test ι d K)) : 2 * q.atomCount ≤ q.nodeCount + 1 := by
    induction q <;> simp only [Circuit.nodeCount, Circuit.atomCount] <;> omega
  have := leaves (p.port.test c)
  have := p.port.test_size_le c
  have := (p.measure_exact v c).2
  omega

end Yulang.Demand.Interface
