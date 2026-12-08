import Yulang.I144ComposedControlsC691

/-! A partial finite-mask gate on the actual returned compositional plan.
Unknown guard summaries do not become failures of source typing. -/
namespace Yulang.I144.C691.ComposedGate
open C690.Fragment (Program)
open C690.Interface (Typed)
open C691.Composed (Code Packet NextOutcome)
open C690.FiniteApplication (valuation)
open Core.PresenceGeneration (TyTerm)
open CommonPayloadProjection (fieldType)
open CommonEffectRequestGeneration (Computation)
open Yulang.I143.C689
open BaseUnionCode (Mask)

def primitive (v : Fin n → Mask) : Code n → Option (TyTerm Empty)
  | .existing old => C690.ResidualGate.primitive v old
  | .branch _ a b => do return .union (← primitive v a) (← primitive v b)
  | _ => none

theorem primitive_exact (v : Fin n → Mask) (ir : Code n) (t : TyTerm Empty)
    (known : primitive v ir = some t) :
    (ir.read (valuation v)).1 = t.eval Common.model Empty.elim := by
  induction ir generalizing t with
  | existing old => exact C690.ResidualGate.primitive_eval v old t known
  | branch c a b _ ia ib =>
    cases h : primitive v a <;> cases k : primitive v b <;> simp [primitive,h,k] at known
    rename_i p q
    subst t
    simp only [Code.read,TyTerm.eval,ia _ h,ib _ k]
  | _ => contradiction

structure Test (v : Fin n → Mask) (ir : Code n) where
  answer : Bool
  exact : answer = true ↔ ir.Holds (valuation v)

def boolCheck (v : Fin n → Mask) (g : Code n) :
    Option {b : Bool // b = true ↔ Common.Subtype (g.read (valuation v)).1 (.base .bool)} :=
  match hg : primitive v g with
  | none => none
  | some known =>
    match hm : FiniteUnionReduction.compare known (.base .bool) with
    | none => none
    | some yes => some ⟨yes,by
      rw [primitive_exact v g known hg]
      exact (FiniteUnionReduction.exact_comparison known (.base .bool) yes hm Empty.elim).symm⟩

theorem projected_test (l : Nat) (t : Common.Ty) :
    (fieldType [] l t).isSome = true ↔ ∃ a, fieldType [] l t = some a := by
  cases h : fieldType [] l t <;> simp

def test (v : Fin n → Mask) : (ir : Code n) → Option (Test v ir)
  | .existing ir => do
    let old ← C690.ResidualGate.test v ir
    some ⟨old.answer,old.exact⟩
  | .pair a b => do
    let p ← test v a
    let q ← test v b
    some ⟨p.answer && q.answer,Bool.and_eq_true_iff.trans (and_congr p.exact q.exact)⟩
  | .variant _ a => do
    let p ← test v a
    some ⟨p.answer,p.exact⟩
  | .branch g a b => do
    let guard ← test v g
    let kind ← boolCheck v g
    let p ← test v a
    let q ← test v b
    some ⟨(guard.answer && kind.val) && (p.answer && q.answer),
      Bool.and_eq_true_iff.trans <| and_congr
        (Bool.and_eq_true_iff.trans (and_congr guard.exact kind.property))
        (Bool.and_eq_true_iff.trans (and_congr p.exact q.exact))⟩
  | .record _ a b => do
    let p ← test v a
    let q ← test v b
    let shape := CommonDefaultRequired.recordShape (b.read (valuation v)).1
    let width := CommonRecordTargetProfiles.subtype_emptyRecord_iff (b.read (valuation v)).1
    some ⟨p.answer && (q.answer && shape),
      Bool.and_eq_true_iff.trans <| and_congr p.exact
        (Bool.and_eq_true_iff.trans (and_congr q.exact width.symm))⟩
  | .field tag a => do
    let p ← test v a
    let probe := (fieldType [] tag (a.read (valuation v)).1).isSome
    some ⟨p.answer && probe,Bool.and_eq_true_iff.trans (and_congr p.exact (projected_test _ _))⟩

inductive Readback {s : Nat} (i : SymbolicEntry.Input n) (v : Fin n → Mask) where
  | inherited : Selection (s := s) i v → Readback i v
  | pending (p : Packet i.table i.ast)
  | confirmed (p : Packet i.table i.ast) (ready : p.code.Holds (valuation v))
  | emptyHere (no : ∀ out, ¬ Typed (Program.family (s := s) i) (valuation v) out)

def Readback.label : Readback (s := s) i v → String
  | .inherited r => r.label
  | .pending _ => "model pending"
  | .confirmed _ _ => "checked"
  | .emptyHere _ => "empty here"

def validate (i : SymbolicEntry.Input n) (v : Fin n → Mask) :
    NextOutcome (Program.family (s := s) i) → Readback (s := s) i v
  | .inherited old => .inherited (C691.validate i v old)
  | .plan _ p =>
    match test v p.code with
    | none => .pending p
    | some info =>
      if yes : info.answer = true then .confirmed p (info.exact.mp yes)
      else .emptyHere (fun c t => yes (info.exact.mpr ((p.exact (valuation v) c).mp t).1))

theorem confirmed_exact (i : SymbolicEntry.Input n) (v : Fin n → Mask) (p : Packet i.table i.ast)
    (good : p.code.Holds (valuation v)) (out : Computation) :
    Typed (Program.family (s := s) i) (valuation v) out ↔
      Core.PresenceGeneration.Comp.le Common.model (p.code.read (valuation v)) out :=
  (p.exact (valuation v) out).trans ⟨And.right,fun h => ⟨good,h⟩⟩

theorem unknown_preserves (i : SymbolicEntry.Input n) (v : Fin n → Mask) (p : Packet i.table i.ast)
    (no : test v p.code = none) :
    validate i v (NextOutcome.plan (s := s) i p) = .pending p := by simp [validate,no]

end Yulang.I144.C691.ComposedGate
