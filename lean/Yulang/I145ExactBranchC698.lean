import Yulang.I145ExactCallsC698

/-! Branches retain the condition subtype obligation and both arm obligations,
even when their variable occurrences or public rows coincide. -/
namespace Yulang.I145.C698.Relation

open Core.PresenceGeneration
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (SemanticSignature)
open Yulang.I145.C697.Emitter
open Yulang.I145.C697.ActionScope (join_down)
open Yulang.I145.C697.Clamp (union_mono)
open Yulang.I144.C690.FamilySemantics (le_trans)
open Yulang.I143.C679.LetEta (comp_refl)

theorem branch_at {S : List SemanticSignature} {Γ : List (CommonEffectRecursiveSource.Binding s)}
    {γ : Name n → Computation} {c l r : Step n} {g e f : CommonEffectRecursiveSource.Expr s}
    (hc : ExactAt S Γ g γ c) (hl : ExactAt S Γ e γ l) (hr : ExactAt S Γ f γ r) :
    ExactAt S Γ (.branch g e f) γ
      ⟨⟨merge l.code.ty r.code.ty,join c.code.row (join l.code.row r.code.row)⟩,
        c.needs ++ [.val c.code.ty (.base .bool)] ++ (l.needs ++ r.needs),none⟩ := by
  intro out
  let z := c.code.row.eval Common.model γ
  let a := l.code.eval Common.model γ
  let b := r.code.eval Common.model γ
  let v := (merge l.code.ty r.code.ty).eval Common.model γ
  have eqv : Yulang.I145.C697.Clamp.VE v (.union a.1 b.1) := eval_merge _ _ γ
  change CommonEffectRecursiveSource.Typing S Γ (.branch g e f) out ↔
    AllNeeds γ ((c.needs ++ [.val c.code.ty (.base .bool)]) ++ (l.needs ++ r.needs)) ∧
    Comp.le Common.model (v,(join c.code.row (join l.code.row r.code.row)).eval Common.model γ) out
  rw [eval_join,eval_join,all_append,oneAppended,all_append,CommonEffectRecursiveSource.Typing.branch_iff]
  constructor
  · rintro ⟨z',a',b',cT,lT,rT,bound⟩
    have C := (hc _).mp cT
    have L := (hl _).mp lT
    have R := (hr _).mp rT
    refine ⟨⟨⟨C.1,C.2.1⟩,L.1,R.1⟩,le_trans _ (.union a'.1 b'.1,
      Common.rowJoin z' (Common.rowJoin a'.2 b'.2)) _ ?_ bound⟩
    exact ⟨Common.subtype_trans eqv.1 (union_mono L.2.1 R.2.1),
      join_down C.2.2 (join_down L.2.2 R.2.2)⟩
  · rintro ⟨⟨⟨cOK,cFits⟩,lOK,rOK⟩,bound⟩
    refine ⟨z,a,b,(hc _).mpr ⟨cOK,cFits,Common.rowLe_refl _⟩,
      (hl _).mpr ⟨lOK,comp_refl _⟩,(hr _).mpr ⟨rOK,comp_refl _⟩,?_⟩
    exact ⟨Common.subtype_trans eqv.2 bound.1,bound.2⟩

end Yulang.I145.C698.Relation
