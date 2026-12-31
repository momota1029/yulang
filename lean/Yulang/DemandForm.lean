import Yulang.DemandOutput
import Yulang.DemandFootprint

/-! # A conditional principal computation over arbitrary input slots

The guard captures typability at *some* output. The two projections
describe the least output whenever that guard holds. Both interpretations
use exactly the same assignment, even across disjunctive tests.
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

structure Port (ι : Type) (d : Nat) (K : Type) where
  out : Output ι d K
  fx : Footprint ι d K

structure Form (ι : Type) (d : Nat) (K : Type) where
  port : Port ι d K
  guard : Circuit (Test ι d K)

local notation "P" => Port ι d K
local notation "F" => Form ι d K

def Port.clean (p : P) : P := ⟨p.out, .known []⟩

def Port.constant (a : C) : P := ⟨.known a.1, .known a.2⟩

variable [DecidableEq K]

def Port.read (v : ι → C) (p : P) : C := (p.out.read v, p.fx.read v)

def Port.test (p : P) (c : C) : Circuit (Test ι d K) :=
  Circuit.conj (p.out.test c.1) (p.fx.test c.2)

theorem Port.test_iff (v : ι → C) (p : P) (c : C) :
    (p.test c).Holds (Test.Holds v) ↔ Comp.le M (p.read v) c := by
  rw [test, Circuit.conj_iff]
  exact and_congr (Output.test_iff v p.out c.1) (Footprint.test_iff v p.fx c.2)

def Exact (s : Op → Signature M K) (Γ : List (Binding M Op K (Fin d)))
    (v : ι → C) (e : E) (p : F) : Prop :=
  ∀ c, Typing M V s Γ e c ↔ p.guard.Holds (Test.Holds v) ∧ Comp.le M (p.port.read v) c

end Yulang.Demand.Interface
