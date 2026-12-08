import Yulang.I145NoStrayC698

/-! A local bridge from the actual emitted step and its remaining finite
goals to the independent source judgement, all result computations
quantified. The witnesses in the old packet remain explicit. -/
namespace Yulang.I145.C698.Relation

open Core.PresenceGeneration
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing Expr Binding SemanticSignature)
open Yulang.I145.C697.Emitter
open Yulang.I145.C697.Emitter.Data (fieldRead_exact)
open Yulang.I145.C697.Clamp (VE)
open Yulang.I145.C697.Arrow (readApp fnValue fixed_function)
open Yulang.I144.C690.FamilySemantics (le_trans)
open Yulang.I143.C679.LetEta (pure comp_refl)
open Common (rowJoin rowEmpty rowLe rowLe_refl subtype_refl)

def Lower (γ : Name n → Computation) (q : Step n) (out : Computation) : Prop :=
  AllNeeds γ q.needs ∧ Comp.le Common.model (q.code.eval Common.model γ) out

def ExactAt (S : List SemanticSignature) (Γ : List (CommonEffectRecursiveSource.Binding s)) (e : CommonEffectRecursiveSource.Expr s)
    (γ : Name n → Computation) (q : Step n) : Prop :=
  ∀ out, CommonEffectRecursiveSource.Typing S Γ e out ↔ Lower γ q out

theorem all_append (γ : Name n → Computation) (p q : List (Need n)) :
    AllNeeds γ (p++q) ↔ AllNeeds γ p ∧ AllNeeds γ q := by
  simp only [AllNeeds,List.forall_mem_append]

theorem oneAppended (γ : Name n → Computation) (p : List (Need n)) (k : Need n) :
    AllNeeds γ (p++[k]) ↔ AllNeeds γ p ∧ k.Holds γ := by
  simp only [AllNeeds,List.forall_mem_append,List.forall_mem_singleton]

theorem literal_at (S : List SemanticSignature) (Γ : List (CommonEffectRecursiveSource.Binding s))
    (γ : Name n → Computation) (b : Inference.Base) :
    ExactAt S Γ (.lit b) γ (Step.pure (.base b)) := fun out =>
  (CommonEffectRecursiveSource.Typing.lit_iff _ _ _ _).trans ⟨fun h => ⟨fun _ no => (by cases no),h⟩,And.right⟩

theorem empty_at (S : List SemanticSignature) (Γ : List (CommonEffectRecursiveSource.Binding s)) (γ : Name n → Computation) :
    ExactAt S Γ .emptyRecord γ (Step.pure .exactEmpty) := fun out =>
  (CommonEffectRecursiveSource.Typing.emptyRecord_iff _ _ _).trans ⟨fun h => ⟨fun _ no => (by cases no),h⟩,And.right⟩

theorem mono_at (S : List SemanticSignature) (Γ : List (CommonEffectRecursiveSource.Binding s)) (γ : Name n → Computation)
    (k : Nat) (x : Code n) (atIndex : Γ[k]? = some (.mono (x.eval Common.model γ))) :
    ExactAt S Γ (.var k) γ ⟨x,[],none⟩ := fun out =>
  (Yulang.I143.C679.PurePairLet.mono_var atIndex).trans
    ⟨fun h => ⟨fun _ no => (by cases no),h⟩,And.right⟩

theorem pair_at {S : List SemanticSignature} {Γ : List (CommonEffectRecursiveSource.Binding s)} {e f : CommonEffectRecursiveSource.Expr s}
    {γ : Name n → Computation} {a b : Step n}
    (p : ExactAt S Γ e γ a) (q : ExactAt S Γ f γ b) :
    ExactAt S Γ (.pair e f) γ (a.combine .pair b) := by
  intro out
  have codeEval : ((a.combine .pair b).code.eval Common.model γ) =
      (Common.pair (a.code.eval Common.model γ).1 (b.code.eval Common.model γ).1,
       rowJoin (a.code.eval Common.model γ).2 (b.code.eval Common.model γ).2) := by
    exact Prod.ext rfl (eval_join a.code.row b.code.row γ)
  change CommonEffectRecursiveSource.Typing S Γ (.pair e f) out ↔ AllNeeds γ (a.needs++b.needs) ∧
    Comp.le Common.model ((a.combine .pair b).code.eval Common.model γ) out
  rw [all_append,codeEval,CommonEffectRecursiveSource.Typing.pair_iff]
  constructor
  · rintro ⟨x,y,tx,ty,bound⟩
    have hx := (p x).mp tx
    have hy := (q y).mp ty
    exact ⟨⟨hx.1,hy.1⟩,le_trans _ (Common.pair x.1 y.1,rowJoin x.2 y.2) _
      ⟨(Common.common_pair_iff _ _ _ _).mpr ⟨hx.2.1,hy.2.1⟩,
        Yulang.I145.C697.ActionScope.join_down hx.2.2 hy.2.2⟩ bound⟩
  · rintro ⟨⟨hx,hy⟩,bound⟩
    exact ⟨_,_,(p _).mpr ⟨hx,comp_refl _⟩,(q _).mpr ⟨hy,comp_refl _⟩,bound⟩

theorem record_at {S : List SemanticSignature} {Γ : List (CommonEffectRecursiveSource.Binding s)} {e f : CommonEffectRecursiveSource.Expr s}
    {γ : Name n → Computation} {a b : Step n} (tag : Nat)
    (p : ExactAt S Γ e γ a) (q : ExactAt S Γ f γ b) :
    ExactAt S Γ (.record tag e f) γ
      {(a.combine (.record tag) b) with needs := (a.needs++b.needs) ++ [.val b.code.ty .emptyRecord]} := by
  intro out
  have codeEval : ((a.combine (.record tag) b).code.eval Common.model γ) =
      (Common.record tag (a.code.eval Common.model γ).1 (b.code.eval Common.model γ).1,
       rowJoin (a.code.eval Common.model γ).2 (b.code.eval Common.model γ).2) := by
    exact Prod.ext rfl (eval_join a.code.row b.code.row γ)
  change CommonEffectRecursiveSource.Typing S Γ (.record tag e f) out ↔ AllNeeds γ ((a.needs++b.needs) ++ [_]) ∧
    Comp.le Common.model ((a.combine (.record tag) b).code.eval Common.model γ) out
  rw [oneAppended,all_append,codeEval,CommonEffectRecursiveSource.Typing.record_iff]
  constructor
  · rintro ⟨x,y,tx,ty,width,bound⟩
    have hx := (p x).mp tx
    have hy := (q y).mp ty
    exact ⟨⟨⟨hx.1,hy.1⟩,Common.subtype_trans hy.2.1 width⟩,le_trans _
      (Common.record tag x.1 y.1,rowJoin x.2 y.2) _
      ⟨Common.common_record_mono tag hx.2.1 hy.2.1,
        Yulang.I145.C697.ActionScope.join_down hx.2.2 hy.2.2⟩ bound⟩
  · rintro ⟨⟨⟨hx,hy⟩,width⟩,bound⟩
    exact ⟨_,_,(p _).mpr ⟨hx,comp_refl _⟩,(q _).mpr ⟨hy,comp_refl _⟩,width,bound⟩

theorem field_at {S : List SemanticSignature} {Γ : List (CommonEffectRecursiveSource.Binding s)} {e : CommonEffectRecursiveSource.Expr s}
    {γ : Name n → Computation} {a : Step n} (tag : Nat) (value : Ty n)
    (read : recordField tag a.code.ty = some value) (p : ExactAt S Γ e γ a) :
    ExactAt S Γ (.field tag e) γ ⟨⟨value,a.code.row⟩,a.needs,none⟩ := by
  intro out
  rw [CommonEffectRecursiveSource.Typing.field_iff]
  constructor
  · rintro ⟨b,r,inside,upper⟩
    have check := (p _).mp inside
    have m := (fieldRead_exact tag _ _ read γ b).mp check.2.1
    exact ⟨check.1,le_trans _ (b,r) _ ⟨m,check.2.2⟩ upper⟩
  · rintro ⟨ok,outRel⟩
    exact ⟨value.eval Common.model γ,a.code.row.eval Common.model γ,
      (p _).mpr ⟨ok,(fieldRead_exact tag _ _ read γ _).mpr (subtype_refl _),rowLe_refl _⟩,outRel⟩

theorem variant_at {S : List SemanticSignature} {Γ : List (CommonEffectRecursiveSource.Binding s)} {e : CommonEffectRecursiveSource.Expr s}
    {γ : Name n → Computation} {a : Step n} (tag : Nat) (p : ExactAt S Γ e γ a) :
    ExactAt S Γ (.variant tag e) γ ⟨⟨.variant tag a.code.ty,a.code.row⟩,a.needs,none⟩ := by
  intro out
  rw [CommonEffectRecursiveSource.Typing.variant_iff]
  constructor
  · rintro ⟨b,inside,upper⟩
    have check := (p _).mp inside
    exact ⟨check.1,le_trans _ (Common.variant tag b.1,b.2) _
      ⟨(Common.common_variant_iff _ _ _).mpr check.2.1,check.2.2⟩ upper⟩
  · rintro ⟨ok,outRel⟩
    exact ⟨_,(p _).mpr ⟨ok,comp_refl _⟩,outRel⟩

end Yulang.I145.C698.Relation
