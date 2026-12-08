import Yulang.I145ExactRequestC698

/-! Rigid named subtraction composes with the independent handler judgement.
In particular the continuation is rebound to the exact emitted action,
not to a guessed wider computation. -/
namespace Yulang.I145.C698.Relation

open Core.PresenceGeneration
open CommonEffectRequestGeneration (Computation Permission)
open CommonEffectRecursiveSource (SemanticSignature)
open Yulang.I145.C697.Emitter
open Yulang.I145.C697.ActionScope (join_down)
open Yulang.I145.C697.Clamp (union_mono)
open Yulang.I144.C693.GenericFamily (semantics fromFamily)
open Yulang.I143.C688.SymbolicCenter (Ref)
open Yulang.I144.C690.HandlerComposition (returns operation return_transport operation_transport residual_mono)
open Yulang.I144.C690.CaptureTransport (typing_refines)
open Yulang.I144.C690.FamilySemantics (le_trans)
open Yulang.I143.C679.LetEta (comp_refl)

theorem handler_at {table : Table n} {Γ : List (CommonEffectRecursiveSource.Binding 1)}
    {v : Fin n → Common.Ty} {slots : Nat → Computation} {a b c : Step n}
    {x y z : CommonEffectRecursiveSource.Expr 1} (perm : Permission)
    (op : Nat) (d : Ref n) (tail : Row n) (dAt : table[op]? = some d)
    (allowed : perm.allows d.declaration = true)
    (minus : Yulang.I145.C697.Named.minus [d.declaration] a.code.row = some tail)
    (A : ExactAt (semantics (fromFamily table) v) Γ x (decode v slots) a)
    (B : ExactAt (semantics (fromFamily table) v) (returns Γ (a.code.eval Common.model (decode v slots)))
      y (decode v slots) b)
    (C : ExactAt (semantics (fromFamily table) v)
      (operation Γ (familySignature v d) Fin.elim0 (a.code.eval Common.model (decode v slots)))
      z (decode v slots) c) :
    ExactAt (semantics (fromFamily table) v) Γ (.handler perm op x y z) (decode v slots)
      ⟨⟨merge b.code.ty c.code.ty,join tail (join b.code.row c.code.row)⟩,
        a.needs ++ b.needs ++ c.needs,none⟩ := by
  intro out
  let γ := decode v slots
  let a' := a.code.eval Common.model γ
  let b' := b.code.eval Common.model γ
  let c' := c.code.eval Common.model γ
  let t := CommonSignedRows.commonResidual [d.declaration] a'.2
  let merged := (merge b.code.ty c.code.ty).eval Common.model γ
  have minusEval : tail.eval Common.model γ = t := Yulang.I145.C697.Named.minus_eval [d.declaration] 1 _ _ _ minus
  have equiv : Yulang.I145.C697.Clamp.VE merged (.union b'.1 c'.1) := eval_merge _ _ γ
  have lookup := familySignature_lookup table v op d dAt
  change CommonEffectRecursiveSource.Typing _ _ (.handler perm op x y z) out ↔
    AllNeeds γ ((a.needs ++ b.needs) ++ c.needs) ∧
    Comp.le Common.model (merged,(join tail (join b.code.row c.code.row)).eval Common.model γ) out
  rw [all_append,all_append,eval_join,eval_join,minusEval,CommonEffectRecursiveSource.Typing.handler_iff]
  constructor
  · rintro ⟨signature,found,_,input,returned,xT,yT,arms⟩
    obtain rfl := Option.some.inj (found.symm.trans lookup)
    have ac := (A _).mp xT
    have bc := (B _).mp (typing_refines yT (return_transport Γ a' input ac.2))
    obtain ⟨operated,zT,val,er⟩ := arms Fin.elim0
    have cc := (C _).mp (typing_refines zT (operation_transport Γ _ _ a' input ac.2))
    refine ⟨⟨⟨ac.1,bc.1⟩,cc.1⟩,Common.subtype_trans equiv.1
      (Common.subtype_trans (union_mono bc.2.1 cc.2.1) val),?_⟩
    exact fun j h => er j ((join_down (residual_mono _ _ _ ac.2.2) (join_down bc.2.2 cc.2.2)) j h)
  · rintro ⟨⟨⟨aOK,bOK⟩,cOK⟩,upper⟩
    refine ⟨familySignature v d,lookup,allowed,a',b',(A _).mpr ⟨aOK,comp_refl _⟩,
      (B _).mpr ⟨bOK,comp_refl _⟩,?_⟩
    intro locals
    have same : locals = Fin.elim0 := funext (fun k => k.elim0)
    subst locals
    exact ⟨c',(C _).mpr ⟨cOK,comp_refl _⟩,Common.subtype_trans equiv.2 upper.1,upper.2⟩

theorem computed_let_at {S : List SemanticSignature} {Γ : List (CommonEffectRecursiveSource.Binding s)}
    {γ : Name n → Computation} {a b : Step n} {x y : CommonEffectRecursiveSource.Expr s}
    (computed : x.isValue = false)
    (A : ExactAt S Γ x γ a) (B : ExactAt S (returns Γ (a.code.eval Common.model γ)) y γ b) :
    ExactAt S Γ (.letE x y) γ
      ⟨⟨b.code.ty,join a.code.row b.code.row⟩,a.needs ++ b.needs,none⟩ := by
  intro out
  change CommonEffectRecursiveSource.Typing S Γ (.letE x y) out ↔ AllNeeds γ (a.needs ++ b.needs) ∧
    Comp.le Common.model ((b.code.eval Common.model γ).1,(join a.code.row b.code.row).eval Common.model γ) out
  rw [all_append,eval_join,CommonEffectRecursiveSource.Typing.letComputed_iff _ _ _ _ _ computed]
  constructor
  · rintro ⟨input,result,xT,yT,upper⟩
    have ac := (A _).mp xT
    have bc := (B _).mp (typing_refines yT (return_transport Γ _ input ac.2))
    exact ⟨⟨ac.1,bc.1⟩,le_trans _ (result.1,Common.rowJoin input.2 result.2) _
      ⟨bc.2.1,join_down ac.2.2 bc.2.2⟩ upper⟩
  · rintro ⟨⟨aOK,bOK⟩,bound⟩
    exact ⟨_,_,(A _).mpr ⟨aOK,comp_refl _⟩,(B _).mpr ⟨bOK,comp_refl _⟩,bound⟩

end Yulang.I145.C698.Relation
