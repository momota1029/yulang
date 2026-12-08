import Yulang.I145EmitterAlgebraC697

/-! Eliminate the call domain search without a type shape premise:
choosing the actual argument is exact for a contravariant function
constraint. This feeds a symbolic inequality; it does not assume a
successful call or recognize a predefined callee form. -/
namespace Yulang.I145.C697.ExactCall

open Core.PresenceGeneration
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing)
open Yulang.I144.C693.GenericFamily
open Yulang.I145.C697.Arrow
open Yulang.I144.C690.FamilySemantics (le_trans)
open Yulang.I143.C679.LetEta (comp_refl)

theorem constrain_to_argument (f x out : Computation) :
    readApp f x out ↔
      ∃ res row, Comp.le Common.model f (fnValue x res row) ∧
        Comp.le Common.model (evalRows row res) out := by
  constructor
  · rintro ⟨dom,res,row,bound,checked,byOut⟩
    have arrow : Comp.le Common.model (fnValue dom res row) (fnValue x res row) :=
      (arrow_le _ _ _ _ _ _).mpr ⟨checked,comp_refl _,Common.rowLe_refl _⟩
    exact ⟨res,row,le_trans _ _ _ bound arrow,byOut⟩
  · rintro ⟨res,row,ok,r⟩
    exact ⟨x,res,row,ok,comp_refl _,r⟩

section Packet
variable {n s : Nat} {E : Type} {table : List (Decl n)}
variable {Γ : Decoder n s E} {a f : CommonEffectRecursiveSource.Expr s}

theorem actual_call_type_bound (f₀ : Packet table E Γ f) (a₀ : Packet table E Γ a)
    (v : Fin n → Common.Ty) (e : E) (out : Computation) :
    Typing (semantics table v) (Γ v e) (.app f a) out ↔
      ∃ pf px res, f₀.check v e pf ∧ a₀.check v e px ∧
        Common.Subtype (f₀.read v e pf).1
          (Comp.arrow Common.model (a₀.read v e px) res) ∧
        Comp.le Common.model (evalRows (f₀.read v e pf).2 res) out := by
  rw [(app f₀ a₀).exact,actual_app_choices]
  constructor
  · rintro ⟨pf,px,hf,hx,call⟩
    obtain ⟨res,row,check,outBound⟩ := (constrain_to_argument _ _ _).mp call
    exact ⟨pf,px,res,hf,hx,check.1,le_trans _ _ _
      (rows_mono check.2 (comp_refl res)) outBound⟩
  · rintro ⟨pf,px,length,hf,hx,domain,outBound⟩
    exact ⟨pf,px,hf,hx,(constrain_to_argument _ _ _).mpr
      ⟨length,(f₀.read v e pf).2,⟨domain,Common.rowLe_refl _⟩,outBound⟩⟩

end Packet

open Yulang.I145.C697.Emitter

def materialize (f x : Step n) (next : Nat) : Step n × Nat :=
  let fresh := localName next
  let r : Code n := .var fresh
  let expectation := TyTerm.arrow x.code.ty x.code.row r.ty r.row
  (⟨⟨r.ty,join f.code.row r.row⟩,f.needs ++ x.needs ++ [.val f.code.ty expectation],none⟩,next+1)

theorem materialize_reads (f x : Step n) (next : Nat) (γ : Name n → Computation) :
    (materialize f x next).1.code.eval Common.model γ =
      evalRows (f.code.row.eval Common.model γ) (γ (localName next)) := by
  change (_, (join f.code.row (.var (localName next))).eval Common.model γ) = _
  rw [eval_join]
  rfl

theorem materialize_check (f x : Step n) (next : Nat) (γ : Name n → Computation) :
    (∀ goal ∈ (materialize f x next).1.needs, goal.Holds γ) ↔
      (∀ goal ∈ f.needs, goal.Holds γ) ∧ (∀ goal ∈ x.needs, goal.Holds γ) ∧
        Common.Subtype (f.code.ty.eval Common.model γ)
          (Comp.arrow Common.model (x.code.eval Common.model γ) (γ (localName next))) := by
  simp only [materialize,List.forall_mem_append,List.forall_mem_singleton,Need.Holds]
  exact and_assoc

end Yulang.I145.C697.ExactCall
