import Yulang.I144MaskedScopeC693

/-! Lexical access and semantic variation are separate. An arm may use a
private binder if its authored type is invariant under private locals.
The captured symbolic family valuation is unchanged. -/
namespace Yulang.I144.C693.GenericFamily
open CommonEffectRequestGeneration (Computation localEnv)
open CommonEffectRecursiveSource (Binding)
open Core.PresenceGeneration (RowTerm TyTerm Comp)
open Yulang.I143.C679.LetEta (pure)

def closedRow : RowTerm α → Bool
  | .var _ => false
  | .empty => true
  | .join a b => closedRow a && closedRow b

def closedType : TyTerm α → Bool
  | .var _ => false
  | .base _ | .bottom | .top | .emptyRecord | .exactEmpty => true
  | .union a b | .inter a b | .pair a b | .record _ a b | .recordDefault _ a b => closedType a && closedType b
  | .required _ a | .variant _ a => closedType a
  | .arrow a r b q => closedType a && closedRow r && closedType b && closedRow q

theorem closedRow_eval (r : RowTerm α) (h : closedRow r = true) (a b : α → Computation) :
    r.eval Common.model a = r.eval Common.model b := by
  induction r with
  | var => contradiction
  | empty => rfl
  | join f g hf hg =>
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp h
    simp only [RowTerm.eval,hf x,hg y]

theorem closedType_eval (t : TyTerm α) (h : closedType t = true) (ρ σ : α → Computation) :
    t.eval Common.model ρ = t.eval Common.model σ := by
  induction t with
  | var => contradiction
  | base | bottom | top | emptyRecord | exactEmpty => rfl
  | union a b ha hb | inter a b ha hb | pair a b ha hb | record _ a b ha hb | recordDefault _ a b ha hb =>
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp h
    simp only [TyTerm.eval,ha x,hb y]
  | required _ a ha | variant _ a ha =>
    simp only [TyTerm.eval,ha h]
  | arrow a r b q ha hb =>
    obtain ⟨prior,tq⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨prior,tb⟩ := Bool.and_eq_true_iff.mp prior
    obtain ⟨ta,tr⟩ := Bool.and_eq_true_iff.mp prior
    simp only [TyTerm.eval,ha ta,hb tb,closedRow_eval r tr ρ σ,closedRow_eval q tq ρ σ]

def Centre.stable : Centre n m → Bool
  | .fixed _ | .parameter _ => true
  | .authored t => closedType t

theorem stable_eval (t : Centre n m) (h : t.stable = true) (v : Fin n → Common.Ty)
    (a b : Fin m → Common.Ty) : t.eval v a = t.eval v b := by
  cases t with
  | fixed | parameter => rfl
  | authored t => exact closedType_eval t h _ _

def stableUse (r : Decl n) : Nat → Bool
  | 0 => r.arg.stable
  | 1 => r.result.stable
  | _ => true

theorem stable_operation_context (r : Decl n) (v : Fin n → Common.Ty)
    (a b : Fin r.locals → Common.Ty) (Γ : List (Binding s)) (input : Computation) :
    MaskedScope.Agree (semantics table v) (stableUse r)
      (C690.HandlerComposition.operation Γ (r.interpret v) a input)
      (C690.HandlerComposition.operation Γ (r.interpret v) b input) := by
  intro j on c
  cases j with
  | zero =>
    have invariant := stable_eval r.arg on v a b
    change CommonEffectRecursiveSource.BindingLookup _ (.mono (pure (r.arg.eval v a)) :: _) 0 c ↔
      CommonEffectRecursiveSource.BindingLookup _ (.mono (pure (r.arg.eval v b)) :: _) 0 c
    simp [CommonEffectRecursiveSource.BindingLookup,invariant]
  | succ j =>
    cases j with
    | zero =>
      have invariant := stable_eval r.result on v a b
      simp only [C690.HandlerComposition.operation,Decl.interpret,CommonEffectRecursiveSource.BindingLookup,
        List.getElem?_cons_succ,List.getElem?_cons_zero,invariant]
    | succ j => rfl

end Yulang.I144.C693.GenericFamily
