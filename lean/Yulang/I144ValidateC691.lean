import Yulang.I144OuterC691

/-! Freeze the actual hand-off: validate the packet already returned by
the outer entry, without recompiling or taking a supplied hypothesis
as inference input. Failure to validate is not global rejection. -/
namespace Yulang.I144.C691
open C690.Fragment (Program)
open C690.Interface (Typed)
open Yulang.I143.C689
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)
open C690.FiniteApplication (valuation)
open BaseUnionCode (Mask)
variable {s n : Nat}

inductive Selection {s : Nat} (i : SymbolicEntry.Input n) (v : Fin n → Mask) where
  | sourcePending
  | modelPending (p : C690.ResidualComposition.Packet i.table i.ast)
  | checked (p : C690.ResidualComposition.Packet i.table i.ast)
      (ready : p.ir.holds (valuation v))
  | emptyHere (no : ∀ out, ¬ Typed (Program.family (s := s) i) (valuation v) out)

/-- Only the selected packet's own test can release an instance. -/
def validatePacket (i : SymbolicEntry.Input n) (v : Fin n → Mask)
    (p : C690.ResidualComposition.Packet i.table i.ast) : Selection (s := s) i v :=
  match C690.ResidualGate.test v p.ir with
  | none => .modelPending p
  | some check =>
    if yes : check.answer = true then .checked p (check.exact.mp yes)
    else .emptyHere (fun out h => yes (check.exact.mpr ((p.exact (valuation v) out).mp h).1))

def validate (i : SymbolicEntry.Input n) (v : Fin n → Mask) :
    Outcome (Program.family (s := s) i) → Selection (s := s) i v
  | .symbolic _ p => validatePacket i v p
  | .rejected h => .emptyHere (h (valuation v))
  | _ => .sourcePending

def Selection.label : Selection (s := s) i v → String
  | .sourcePending => "source pending"
  | .modelPending _ => "model pending"
  | .checked _ _ => "checked"
  | .emptyHere _ => "empty here"

def Selection.value : Selection (s := s) i v → Option Computation
  | .checked p _ => some (p.ir.read (valuation v))
  | _ => none

end Yulang.I144.C691
