import Yulang.I144IndexedResumptionC690
import Yulang.I143FiniteUnionReduction689

/-! An executable validation method at a supplied valuation in the
finite primitive-union vocabulary. The symbolic program and obligation
were derived before that valuation. Unsupported type forms return
pending instead of silently closing the obligation. -/
namespace Yulang.I144.C690.FiniteApplication
open Common (Ty rowEmpty rowJoin)
open Core.PresenceGeneration (TyTerm)
open CommonEffectRequestGeneration (Computation)
open Yulang.I141.C675 (Resolved)
open Yulang.I143.C688
open Yulang.I143.C689
open FamilyComposition (Code)
open BaseUnionCode (Mask)
open Yulang.I143.C679.LetEta (pure)

def constant : Code n → Option (TyTerm Empty)
  | .literal b => some (.base b)
  | .union a b => do return .union (← constant a) (← constant b)
  | _ => none

private theorem empty_join : rowJoin rowEmpty rowEmpty = rowEmpty := by
  funext k
  exact propext ⟨fun h => h.elim id id,fun h => Or.inl h⟩

theorem constant_eval (code : Code n) (t : TyTerm Empty) (known : constant code = some t)
    (v : Fin n → Ty) : code.read v = pure (t.eval Common.model Empty.elim) := by
  induction code generalizing t with
  | literal b =>
    obtain rfl := Option.some.inj known
    rfl
  | union a b ia ib =>
    cases one : constant a with
    | none => simp [constant,one] at known
    | some x =>
      cases two : constant b with
      | none => simp [constant,one,two] at known
      | some y =>
        have same : TyTerm.union x y = t := by simpa [constant,one,two] using known
        subst t
        change FamilySemantics.unionComp (a.read v) (b.read v) = _
        rw [ia _ one,ib _ two]
        exact Prod.ext rfl empty_join
  | _ => contradiction

def center : Code n → Option (Fin n)
  | .imported c => some c.parameter
  | _ => none

theorem center_exact (code : Code n) (a : SymbolicApplication.Arrow code)
    (checked : SymbolicApplication.inspect code = some a) (idx : Fin n)
    (found : center code = some idx) (v : Fin n → Ty) :
    a.accepts v = pure (v idx) := by
  cases code with
  | imported temp =>
    obtain rfl := Option.some.inj found
    obtain rfl := Option.some.inj checked
    rfl
  | _ => contradiction

variable {table : List (SymbolicCenter.Ref n)} {f x : Resolved 1}

def valuation (v : Fin n → Mask) : Fin n → Ty := fun k => (v k).ty

def gate (p : SymbolicApplication.Packet table f x) (v : Fin n → Mask)
    (checked : SymbolicApplication.inspect p.fn.code = some p.arrow) :
    Option (IndexedResumption.Gate p (valuation v)) :=
  match h : center p.fn.code with
  | none => none
  | some i =>
    match h2 : constant p.arg.code with
    | none => none
    | some lhs =>
      let rhs := (v i).term
      match h3 : FiniteUnionReduction.compare lhs rhs with
      | none => none
      | some answer => some ⟨answer,by
        have l := constant_eval p.arg.code lhs h2 (valuation v)
        have r := center_exact p.fn.code p.arrow checked i h (valuation v)
        have set := BaseUnionOrder.eval_term (v i).items
        have exactRight : rhs.eval Common.model Empty.elim = valuation v i := set
        unfold SymbolicApplication.Packet.Holds
        rw [l,r,← exactRight]
        have compare := FiniteUnionReduction.exact_comparison lhs rhs answer h3 Empty.elim
        exact ⟨fun yes => ⟨compare.mpr yes,Common.rowEmpty_le _⟩,fun bound => compare.mp bound.1⟩⟩

theorem actual_arrow (table : List (SymbolicCenter.Ref n)) (f x : Resolved 1)
    (p : SymbolicApplication.Packet table f x)
    (h : SymbolicApplication.check table f x = some p) :
    SymbolicApplication.inspect p.fn.code = some p.arrow := by
  unfold SymbolicApplication.check at h
  cases e : FamilyComposition.compile table f with
  | none => simp [e] at h
  | some fn =>
    cases ex : FamilyComposition.compile table x with
    | none => simp [e,ex] at h
    | some arg =>
      cases ar : SymbolicApplication.inspect fn.code with
      | none => simp [e,ex,ar] at h
      | some arrow =>
        have set : SymbolicApplication.Packet.mk fn arg arrow = p := by simpa [e,ex,ar] using h
        subst p
        exact ar

def run (table : List (SymbolicCenter.Ref n)) (f x : Resolved 1) (v : Fin n → Mask) :
    Option ((p : SymbolicApplication.Packet table f x) × IndexedResumption.AtValuation p (valuation v)) :=
  match returned : SymbolicApplication.check table f x with
  | none => none
  | some p => some ⟨p,IndexedResumption.discharge p _ (gate p v (actual_arrow table f x p returned))⟩

end Yulang.I144.C690.FiniteApplication
