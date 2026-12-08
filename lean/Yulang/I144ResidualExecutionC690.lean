import Yulang.I144ResidualGateC690

/-! Actual compositional protocol: compile the AST first, then discharge
its retained model test under a finite value assignment. Unsupported
programs and unsupported groundings have distinct pending states. A
negative grounding does not say that the symbolic source is untypable. -/
namespace Yulang.I144.C690.ResidualExecution
open Core.PresenceGeneration (Comp)
open CommonEffectRequestGeneration (Computation)
open Yulang.I141.C675 (Resolved)
open Yulang.I143.C688
open Yulang.I143.C689
open BaseUnionCode (Mask)
open FiniteApplication (valuation)
variable {table : List (SymbolicCenter.Ref n)} {t : Resolved 1}

inductive Outcome (table : List (SymbolicCenter.Ref n)) (t : Resolved 1) (v : Fin n → Mask) where
  | pendingSource
  | pendingIR (p : ResidualComposition.Packet table t)
  | checked (p : ResidualComposition.Packet table t) (admitted : p.ir.holds (valuation v))
  | emptyHere (no : ∀ out, ¬ FamilySemantics.Typed table t (valuation v) out)

def Outcome.label : Outcome table t v → String
  | .pendingSource => "source pending"
  | .pendingIR _ => "valuation pending"
  | .checked _ _ => "checked"
  | .emptyHere _ => "empty here"

def run (table : List (SymbolicCenter.Ref n)) (t : Resolved 1) (v : Fin n → Mask) : Outcome table t v :=
  match ResidualComposition.compile table t with
  | none => .pendingSource
  | some p =>
    match ResidualGate.test v p.ir with
    | none => .pendingIR p
    | some tested =>
      if yes : tested.answer = true then .checked p (tested.exact.mp yes)
      else .emptyHere (fun out typed => yes (tested.exact.mpr ((p.exact (valuation v) out).mp typed).1))

theorem returned_exact (p : ResidualComposition.Packet table t) (v : Fin n → Mask)
    (admitted : p.ir.holds (valuation v)) (out : Computation) :
    FamilySemantics.Typed table t (valuation v) out ↔
      Comp.le Common.model (p.ir.read (valuation v)) out :=
  (p.exact _ _).trans ⟨And.right,fun h => ⟨admitted,h⟩⟩

theorem pending_exact (p : ResidualComposition.Packet table t) (v : Fin n → Mask)
    (out : Computation) :
    FamilySemantics.Typed table t (valuation v) out ↔
      p.ir.holds (valuation v) ∧ Comp.le Common.model (p.ir.read (valuation v)) out := p.exact _ _

theorem empty_refutes_only_current {v : Fin n → Mask} (a : Outcome table t v)
    (h : a.label = "empty here") (out : Computation) :
    ¬ FamilySemantics.Typed table t (valuation v) out := by
  cases a with
  | emptyHere proof => exact proof out
  | _ => simp [Outcome.label] at h

end Yulang.I144.C690.ResidualExecution
